{- HLINT ignore "Use newtype instead of data" -}

module Algesub.SubtypeInferring where

import Algesub.Grammar
import Control.Lens (locally, makeLenses, to, view, (%=))
import Control.Monad.Error.Class (throwError)
import Control.Monad.Except (ExceptT)
import Control.Monad.Reader (ReaderT, asks)
import Control.Monad.State (StateT, gets)
import Data.Foldable (find)
import Text.PrettyPrint.HughesPJClass (Pretty (pPrint), hang, (<+>))

data StcInferCtx pos = StcInferCtx
  { _termScope :: [(TmName, Ty)]
  }

data StcInferEnv pos = StcInferEnv
  { _tyVarCount :: Int,
    _constraints :: [Constraint pos]
  }

data StcInferErr pos
  = MalscopedVarStcInferErr TmName
  deriving (Show, Eq, Ord)

instance Pretty (StcInferErr pos) where
  pPrint (MalscopedVarStcInferErr x) =
    hang "Malscoped variable error:" 4 $
      "The variable" <+> pPrint x <+> "was malscoped"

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

freshVarTy :: (Monad m) => StcInferT pos m Ty
freshVarTy = do
  i <- gets (view tyVarCount)
  tyVarCount %= (1 +)
  return $ VarTy (TyVar i)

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
infer (ConTm _ c args) = undefined -- TODO: lookup datatype and this constructor to get input and output types of constructor
infer (LamTm _ x alpha b) = do
  beta <-
    locally termScope ((x, alpha) :) $
      infer b
  return $ ArrTy alpha beta
infer (AppTm pApp f a) = do
  alpha <- freshVarTy
  beta <- freshVarTy
  phi <- infer f
  alpha' <- infer a
  -- function
  assertSubtype pApp phi (ArrTy alpha beta)
  -- argument
  assertSubtype (getPos a) alpha' alpha
  return $ ArrTy alpha beta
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
