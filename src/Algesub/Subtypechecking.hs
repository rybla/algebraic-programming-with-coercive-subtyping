{- HLINT ignore "Use newtype instead of data" -}

module Algesub.Subtypechecking where

import Algesub.Grammar
import Control.Lens (locally, makeLenses, to, view, (%=))
import Control.Monad.Error.Class (throwError)
import Control.Monad.Except (ExceptT)
import Control.Monad.Reader (ReaderT, asks)
import Control.Monad.State (StateT, gets)
import Data.Foldable (find)
import Data.Map (Map)

-- | Subtypechecking constraint.
data Constraint pos
  = -- | A constraint of the form `alpha <: beta` that implies a coercion at the specified position.
    Constraint pos (Ty pos) (Ty pos)

data StcInferCtx pos = StcInferCtx
  { _termScope :: [(TmName pos, Ty pos)],
    _dataScope :: [(TyName, Data pos)]
  }

data StcInferEnv pos = StcInferEnv
  { _tyVarCount :: Int,
    _constraints :: [Constraint pos]
  }

data StcInferErr pos
  = MalscopedVarStcInferErr (TmName pos)

makeLenses ''StcInferCtx
makeLenses ''StcInferEnv

type StcInferM pos m = ReaderT (StcInferCtx pos) (StateT (StcInferEnv pos) (ExceptT (StcInferErr pos) m))

freshVarTy :: (Monad m) => StcInferM pos m (Ty pos)
freshVarTy = do
  i <- gets (view tyVarCount)
  tyVarCount %= (1 +)
  return $ VarTy (TyVar i)

assertSubtype :: (Monad m) => pos -> Ty pos -> Ty pos -> StcInferM pos m ()
assertSubtype p alpha beta = do
  constraints %= (Constraint p alpha beta :)

-- | Infer the type of a term variable, or throws if the variable is malscoped.
inferVar :: (Monad m) => TmName pos -> StcInferM pos m (Ty pos)
inferVar x =
  asks (view (termScope . to (find (matchTmName x . fst)))) >>= \case
    Nothing -> throwError $ MalscopedVarStcInferErr x
    Just (_, alpha) -> return alpha

infer :: (Monad m) => Tm pos -> StcInferM pos m (Ty pos)
infer (VarTm _ x) = inferVar x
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
  assertSubtype (posOfTm a) alpha' alpha
  return $ ArrTy alpha beta
infer (OmegaTm p delta xi f x b) = do
  beta <-
    locally
      termScope
      ( [ (x, FAppTy delta (OmegaConstTy (OmegaConst p f x))),
          (f, ArrTy (OmegaConstTy (OmegaConst p f x)) xi)
        ]
          ++
      )
      $ infer b
  return $ AlgTy delta beta
infer (LetTm _ x alpha a b) = do
  check alpha a
  locally termScope ((x, alpha) :) $
    infer b
infer (CoercionTm c a) = do
  let (alpha, beta) = fromCoercionToArrow c
  check alpha a
  return beta

check :: (Monad m) => Ty pos -> Tm pos -> StcInferM pos m ()
check alpha a = do
  alpha' <- infer a
  --
  assertSubtype (posOfTm a) alpha' alpha

-- | Solve a collection of constraints, where a solution is a placement of coercions into the original term such that the term is checkable without subtyping.
solveConstraints :: [Constraint pos] -> Map pos (Coercion pos)
solveConstraints _cs = undefined
