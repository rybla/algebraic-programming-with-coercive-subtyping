{- HLINT ignore "Use newtype instead of data" -}

module Algesub.Typechecking where

import Algesub.Grammar
import Control.Lens (at, locally, makeLenses, to, view, (%=), (.=))
import Control.Monad (unless, when)
import Control.Monad.Except (ExceptT, MonadError (throwError))
import Control.Monad.Reader (ReaderT, asks)
import Control.Monad.State (StateT, gets)
import Data.Foldable (find, traverse_)
import Data.Function ((&))
import Data.Map (Map)
import Data.Set qualified as Set
import Text.PrettyPrint (hang, vcat, (<+>))
import Text.PrettyPrint.HughesPJClass (Pretty (pPrint))

--------------------------------------------------------------------------------
-- Types
--------------------------------------------------------------------------------

data TcCtx pos = TcCtx
  { _termScope :: [(TmName, Ty)],
    _dataScope :: Map TyName Data
  }
  deriving (Show, Eq, Ord)

data TcEnv pos = TcEnv
  { _sigma :: Map TyVar Ty,
    _tyVarCount :: Int
  }
  deriving (Show, Eq, Ord)

makeLenses ''TcEnv
makeLenses ''TcCtx

data TcErr pos
  = MaltypedTcErr
      -- | Expected type
      Ty
      -- | Actual type
      Ty
      -- | Maltyped term
      (Tm pos)
  | MaltypedNonArrowTcErr
      -- | Actual type
      Ty
      -- | Maltyped term
      (Tm pos)
  | MalscopedVarTcErr TmName
  | InfiniteSubstitutionTcErr TyVar Ty
  | MalscopedDataConstructorTcErr (Tm pos) TyName TmName
  | MalformedDataConstructorTcErr (Tm pos) TyName TmName [Ty] [Tm pos]
  | DataParamTcErr (Tm pos) Ty
  deriving (Show, Eq, Ord)

instance Pretty (TcErr pos) where
  pPrint (MaltypedTcErr alphaExpected alphaActual a) =
    hang "Maltyped term" 4 . vcat $
      [ "Expected type:" <+> pPrint alphaExpected,
        "Actual type:" <+> pPrint alphaActual,
        "Maltyped term:" <+> pPrint a
      ]
  pPrint (MaltypedNonArrowTcErr alphaActual a) =
    hang "Maltyped term since it doesn't have an arrow type" 4 . vcat $
      [ "Actual type:" <+> pPrint alphaActual,
        "Maltyped term:" <+> pPrint a
      ]
  pPrint (MalscopedVarTcErr a) =
    "Malscoped term:" <+> pPrint a
  pPrint (InfiniteSubstitutionTcErr x alpha) =
    hang "Infinite substitution of a type variable for a type that refers to that type variable" 4 . vcat $
      [ "Variable:" <+> pPrint x,
        "Type:" <+> pPrint alpha
      ]
  pPrint (MalscopedDataConstructorTcErr a delta c) =
    hang "Malscoped data constructor" 4 . vcat $
      [ "Term:" <+> pPrint a,
        "Datatype:" <+> pPrint delta,
        "Constructor:" <+> pPrint c
      ]
  pPrint (MalformedDataConstructorTcErr a delta c doms args) =
    hang "Malformed data constructor" 4 . vcat $
      [ "Term:" <+> pPrint a,
        "Datatype:" <+> pPrint delta,
        "Constructor:" <+> pPrint c,
        "Constructor domains:" <+> pPrint doms,
        "Constructor args:" <+> pPrint args
      ]
  pPrint (DataParamTcErr a alpha) =
    hang "DataParamTy appeared" 4 . vcat $
      [ "Term:" <+> pPrint a,
        "Type the DataParamTy was being compared to:" <+> pPrint alpha
      ]

type TcT pos m = ReaderT (TcCtx pos) (StateT (TcEnv pos) (ExceptT (TcErr pos) m))

--------------------------------------------------------------------------------
-- Computations
--------------------------------------------------------------------------------

freshVarTy :: (Monad m) => TcT pos m TyVar
freshVarTy = do
  i <- gets (view tyVarCount)
  tyVarCount %= (1 +)
  return $ TyVar i

substituteTyVar :: (Monad m) => Tm pos -> TyVar -> Ty -> TcT pos m ()
substituteTyVar a x alpha = do
  case alpha of
    VarTy _ -> return ()
    _ -> when (alpha & collectTyVars & Set.member x) . throwError $ InfiniteSubstitutionTcErr x alpha
  gets (view (sigma . at x)) >>= \case
    Nothing -> do
      sigma . at x .= Just alpha
    Just alpha' -> unifyTy a alpha alpha'

-- | Unifies two types, or throws if they fail to unify. Ignores positions.
unifyTy :: (Monad m) => Tm pos -> Ty -> Ty -> TcT pos m ()
unifyTy a (VarTy x) alpha = do
  substituteTyVar a x alpha
unifyTy a alpha (VarTy x) = do
  substituteTyVar a x alpha
unifyTy a t@(FAppTy delta alpha) t'@(FAppTy delta' alpha') = do
  unless (delta == delta') $ throwError $ MaltypedTcErr t t' a
  unifyTy a alpha alpha'
unifyTy a (ArrTy alpha beta) (ArrTy alpha' beta') = do
  unifyTy a alpha alpha'
  unifyTy a beta beta'
unifyTy a t@(AlgTy delta xi) t'@(AlgTy delta' xi') = do
  unless (delta == delta') $ throwError $ MaltypedTcErr t t' a
  unifyTy a xi xi'
unifyTy a t@(DatTy delta) t'@(DatTy delta') = do
  unless (delta == delta') $ throwError $ MaltypedTcErr t t' a
unifyTy a t@(OmegaTy rho) t'@(OmegaTy rho') = do
  unless (rho == rho') $ throwError $ MaltypedTcErr t t' a
unifyTy a DataParamTy t = throwError $ DataParamTcErr a t
unifyTy a t DataParamTy = throwError $ DataParamTcErr a t
unifyTy a alpha alpha' = throwError $ MaltypedTcErr alpha alpha' a

-- | Infer the type of a term variable, or throws if the variable is malscoped.
inferVar :: (Monad m) => TmName -> TcT pos m Ty
inferVar x =
  asks (view (termScope . to (find ((x ==) . fst)))) >>= \case
    Nothing -> throwError $ MalscopedVarTcErr x
    Just (_, alpha) -> return alpha

inferDataConstructor :: (Monad m) => Tm pos -> TyName -> TmName -> TcT pos m ([Ty], Ty)
inferDataConstructor a delta c = do
  DataVariant _ domsPre <-
    asks (view (dataScope . at delta)) >>= \case
      Nothing -> throwError $ MalscopedDataConstructorTcErr a delta c
      Just (Data dvs) ->
        maybe
          (throwError $ MalscopedDataConstructorTcErr a delta c)
          return
          (dvs & find (\(DataVariant c' _) -> c == c'))

  x <- freshVarTy
  let doms = substituteDataParamTy x <$> domsPre
      cod = FAppTy delta (VarTy x)
  return (doms, cod)

infer :: (Monad m) => Tm pos -> TcT pos m Ty
infer (VarTm _ x) = inferVar x
infer tm@(ConTm _ delta c args) = do
  (doms, cod) <- inferDataConstructor tm delta c
  unless (length args == length doms) . throwError $ MalformedDataConstructorTcErr tm delta c doms args
  args & zip doms & traverse_ (uncurry check)
  return cod
infer (LamTm _ x alpha b) = do
  beta <-
    locally termScope ((x, alpha) :) $
      infer b
  return $ ArrTy alpha beta
infer (AppTm _ f a) =
  infer f >>= \case
    ArrTy alpha beta -> do
      check alpha a
      return beta
    alpha -> throwError $ MaltypedNonArrowTcErr alpha f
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

check :: (Monad m) => Ty -> Tm pos -> TcT pos m ()
check alpha a = unifyTy a alpha =<< infer a
