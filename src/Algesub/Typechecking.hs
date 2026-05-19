module Algesub.Typechecking where

import Algesub.Grammar
import Control.Lens (locally, makeLenses, to, view)
import Control.Monad (unless)
import Control.Monad.Except (ExceptT, MonadError (throwError))
import Control.Monad.Reader (ReaderT, asks)
import Data.Foldable (find)

data TcCtx pos = TcCtx
  { _termScope :: [(TmName pos, Ty pos)],
    _dataScope :: [(TyName, Data pos)]
  }

makeLenses ''TcCtx

data TcErr pos
  = MaltypedTcErr
      -- | Expected type
      (Ty pos)
      -- | Actual type
      (Ty pos)
      -- | Maltyped term
      (Tm pos)
  | MaltypedNonarrowTcErr
      -- | Actual type
      (Ty pos)
      -- | Maltyped term
      (Tm pos)
  | MalscopedVarTcErr (TmName pos)

type TcM pos m = ReaderT (TcCtx pos) (ExceptT (TcErr pos) m)

matchTmName :: TmName pos -> TmName pos -> Bool
matchTmName (TmName _ s1) (TmName _ s2) = s1 == s2

matchTyName :: TyName -> TyName -> Bool
matchTyName (TyName s1) (TyName s2) = s1 == s2

-- | Unifies two types, or throws if they fail to unify. Ignores positions.
unifyTy :: (Monad m) => Tm pos -> Ty pos -> Ty pos -> TcM pos m ()
unifyTy a t@(FAppTy delta alpha) t'@(FAppTy delta' alpha') = do
  unless (matchTyName delta delta') $ throwError $ MaltypedTcErr t t' a
  unifyTy a alpha alpha'
unifyTy a (ArrTy alpha beta) (ArrTy alpha' beta') = do
  unifyTy a alpha alpha'
  unifyTy a beta beta'
unifyTy a alpha alpha' = throwError $ MaltypedTcErr alpha alpha' a

-- | Infer the type of a term variable, or throws if the variable is malscoped.
inferVar :: (Monad m) => TmName pos -> TcM pos m (Ty pos)
inferVar x =
  asks (view (termScope . to (find (matchTmName x . fst)))) >>= \case
    Nothing -> throwError $ MalscopedVarTcErr x
    Just (_, alpha) -> return alpha

infer :: (Monad m) => Tm pos -> TcM pos m (Ty pos)
infer (VarTm _ x) = inferVar x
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
    alpha -> throwError $ MaltypedNonarrowTcErr alpha f
infer (OmegaTm p delta xi f x b) = do
  beta <-
    locally
      termScope
      ( [ (x, FAppTy delta (OmegaVarTy (OmegaVar p f x))),
          (f, ArrTy (OmegaVarTy (OmegaVar p f x)) xi)
        ]
          ++
      )
      $ infer b
  return $ AlgTy delta beta
infer (LetTm _ x alpha a b) = do
  check alpha a
  locally termScope ((x, alpha) :) $
    infer b
infer (DataTm _ delta d a) =
  locally dataScope ((delta, d) :) $
    infer a
infer (CoercionTm c a) = do
  let (alpha, beta) = fromCoercionToArrow c
  check alpha a
  return beta

-- | From a coercion to its domain and codomain.
fromCoercionToArrow :: Coercion pos -> (Ty pos, Ty pos)
fromCoercionToArrow (CataCoercion _ xi delta) = (AlgTy delta xi, ArrTy (DatTy delta) xi)
fromCoercionToArrow (RollCoercion _ delta) = (FAppTy delta (DatTy delta), DatTy delta)
fromCoercionToArrow (UnrollCoercion _ delta) = (DatTy delta, FAppTy delta (DatTy delta))
fromCoercionToArrow (CovariantCoercion _ delta c) =
  let (alpha, beta) = fromCoercionToArrow c
   in (FAppTy delta alpha, FAppTy delta beta)

check :: (Monad m) => Ty pos -> Tm pos -> TcM pos m ()
check alpha a = unifyTy a alpha =<< infer a
