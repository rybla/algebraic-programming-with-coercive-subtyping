{- HLINT ignore "Use newtype instead of data" -}

module Algesub.SubtypeInferring where

import Algesub.Grammar
import Control.Lens (at, locally, makeLenses, to, view, (%=))
import Control.Monad (unless)
import Control.Monad.Error.Class (throwError)
import Control.Monad.Except (ExceptT)
import Control.Monad.Reader (ReaderT, asks)
import Control.Monad.State (StateT, gets)
import Data.Foldable (find, traverse_)
import Data.Function ((&))
import Data.Map (Map)
import Text.PrettyPrint (vcat)
import Text.PrettyPrint.HughesPJClass (Pretty (pPrint), hang, (<+>))

--------------------------------------------------------------------------------
-- Types
--------------------------------------------------------------------------------

data StcInferCtx pos = StcInferCtx
  { _termScope :: [(TmName, Ty)],
    _dataScope :: Map TyName Data
  }

data StcInferEnv pos = StcInferEnv
  { _tyVarCount :: Int,
    _constraints :: [Constraint pos]
  }

data StcInferErr pos
  = MalscopedVarStcInferErr TmName
  | MalscopedDataConstructorStcInferErr (Tm pos) TyName TmName
  | MalformedDataConstructorStcInferErr (Tm pos) TyName TmName [Ty]
  deriving (Show, Eq, Ord)

instance Pretty (StcInferErr pos) where
  pPrint (MalscopedVarStcInferErr x) =
    hang "Malscoped variable error:" 4 $
      "The variable" <+> pPrint x <+> "was malscoped"
  pPrint (MalscopedDataConstructorStcInferErr a delta c) =
    hang "Maltyped data constructor:" 4 . vcat $
      [ hang "Term:" 4 . pPrint $ a,
        hang "Data type:" 4 . pPrint $ delta,
        hang "Data type constructor:" 4 . pPrint $ c
      ]
  pPrint (MalformedDataConstructorStcInferErr a delta c doms) =
    hang "Maltyped data constructor:" 4 . vcat $
      [ hang "Term:" 4 . pPrint $ a,
        hang "Data type:" 4 . pPrint $ delta,
        hang "Data type constructor:" 4 . pPrint $ c,
        hang "Data type constructor parameter types:" 4 . pPrint $ doms
      ]

makeLenses ''StcInferCtx
makeLenses ''StcInferEnv

type StcInferT pos m =
  ReaderT
    (StcInferCtx pos)
    ( StateT
        (StcInferEnv pos)
        ( ExceptT
            (StcInferErr pos)
            m
        )
    )

--------------------------------------------------------------------------------
-- Computations
--------------------------------------------------------------------------------

freshVarTy :: (Monad m) => StcInferT pos m TyVar
freshVarTy = do
  i <- gets (view tyVarCount)
  tyVarCount %= (1 +)
  return $ TyVar i

inferDataConstructor :: (Monad m) => Tm pos -> TyName -> TmName -> StcInferT pos m ([Ty], Ty)
inferDataConstructor a delta c = do
  DataVariant _ domsPre <-
    asks (view (dataScope . at delta)) >>= \case
      Nothing -> throwError (MalscopedDataConstructorStcInferErr a delta c)
      Just (Data dvs) ->
        maybe
          (throwError (MalscopedDataConstructorStcInferErr a delta c))
          return
          (dvs & find (\(DataVariant c' _) -> c == c'))

  x <- freshVarTy
  let doms = substituteDataParamTy x <$> domsPre
      cod = FAppTy delta (VarTy x)

  return (doms, cod)

assertSubtype :: (Monad m) => pos -> Ty -> Ty -> StcInferT pos m ()
assertSubtype p alpha beta = do
  constraints %= (SubtypeConstraint p alpha beta :)

-- | Infer the type of a term variable, or throws if the variable is malscoped.
inferVar :: (Monad m) => TmName -> StcInferT pos m Ty
inferVar x =
  asks (view (termScope . to (find ((x ==) . fst)))) >>= \case
    Nothing -> throwError $ MalscopedVarStcInferErr x
    Just (_, alpha) -> return alpha

-- | Infer the type of a term and the subtyping constraints required for the
-- term to be well-typed.
--
-- Assumes that all types have already been kind-checked (e.g. all datatype
-- references are well-scoped).
infer :: (Monad m) => Tm pos -> StcInferT pos m Ty
infer (VarTm _ x) = inferVar x
infer tm@(ConTm _ delta c args) = do
  (doms, cod) <- inferDataConstructor tm delta c
  unless (length args == length doms) . throwError $ MalformedDataConstructorStcInferErr tm delta c doms
  args & zip doms & traverse_ (uncurry check)
  return cod
infer (LamTm _ x alpha b) = do
  beta <-
    locally termScope ((x, alpha) :) $
      infer b
  return $ ArrTy alpha beta
infer (AppTm _ f a) = do
  alpha <- VarTy <$> freshVarTy
  beta <- VarTy <$> freshVarTy
  phi <- infer f
  assertSubtype (getPos f) phi (ArrTy alpha beta)
  check alpha a
  return beta
infer (OmegaTm _ delta xi rho f x b) = do
  beta <-
    locally
      termScope
      ( [ (x, FAppTy delta (OmegaTy rho)),
          (f, ArrTy (OmegaTy rho) xi)
        ]
          ++
      )
      $ infer b
  return $ AlgTy delta beta
infer (LetTm _ x alpha a b) = do
  check alpha a
  locally termScope ((x, alpha) :) $
    infer b
infer (CoercionTm _ c a) = do
  let (alpha, beta) = fromCoercionToArrow c
  check alpha a
  return beta

check :: (Monad m) => Ty -> Tm pos -> StcInferT pos m ()
check alpha a = do
  alpha' <- infer a
  assertSubtype (getPos a) alpha' alpha
