{- HLINT ignore "Use newtype instead of data" -}

module Algesub.Typechecking where

import Algesub.Grammar
import Control.Lens (locally, makeLenses, to, view)
import Control.Monad (unless)
import Control.Monad.Except (ExceptT, MonadError (throwError))
import Control.Monad.Reader (ReaderT, asks)
import Data.Foldable (find)

--------------------------------------------------------------------------------
-- Types
--------------------------------------------------------------------------------

data TcCtx pos = TcCtx
  { _termScope :: [(TmName, Ty)]
  }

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

type TcT pos m = ReaderT (TcCtx pos) (ExceptT (TcErr pos) m)

--------------------------------------------------------------------------------
-- Computations
--------------------------------------------------------------------------------

-- TODO: actually we do need to handle type variables and unifying type variables

-- | Unifies two types, or throws if they fail to unify. Ignores positions.
unifyTy :: (Monad m) => Tm pos -> Ty -> Ty -> TcT pos m ()
unifyTy a t@(FAppTy delta alpha) t'@(FAppTy delta' alpha') = do
  unless (matchTyName delta delta') $ throwError $ MaltypedTcErr t t' a
  unifyTy a alpha alpha'
unifyTy a (ArrTy alpha beta) (ArrTy alpha' beta') = do
  unifyTy a alpha alpha'
  unifyTy a beta beta'
unifyTy a alpha alpha' = throwError $ MaltypedTcErr alpha alpha' a

-- | Infer the type of a term variable, or throws if the variable is malscoped.
inferVar :: (Monad m) => TmName -> TcT pos m Ty
inferVar x =
  asks (view (termScope . to (find ((x ==) . fst)))) >>= \case
    Nothing -> throwError $ MalscopedVarTcErr x
    Just (_, alpha) -> return alpha

infer :: (Monad m) => Tm pos -> TcT pos m Ty
infer (VarTm _ x) = inferVar x
infer (ConTm _ delta c args) = undefined -- TODO: lookup datatype and this constructor to get input and output types of constructor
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
