{- HLINT ignore "Use newtype instead of data" -}
{-# OPTIONS_GHC -Wno-ambiguous-fields #-}

module Algesub.SubtypeSolving.Impl where

import Algesub.Chronolog
import Algesub.Grammar qualified as G
import Algesub.SubtypeSolving.Common
import Chronolog.Common.Msg (Msg)
import Chronolog.Common.Msg qualified as Msg
import Chronolog.Engine qualified as CgE
import Chronolog.Grammar qualified as Cg
import Control.Lens (makeLenses, to, view, (%=), (.=))
import Control.Monad (unless)
import Control.Monad.Except (ExceptT, MonadError (throwError), runExceptT)
import Control.Monad.Reader (ReaderT, asks)
import Control.Monad.State (MonadState (put), StateT, execStateT, get, gets)
import Control.Monad.Trans (lift)
import Control.Monad.Writer (MonadWriter, WriterT, runWriterT, tell)
import Data.Foldable (traverse_)
import Data.Function ((&))
import Data.Map qualified as Map
import ListT (ListT)
import ListT qualified
import Text.PrettyPrint (hang, (<+>))
import Text.PrettyPrint.HughesPJClass (Pretty (pPrint))
import Utility (bullets)

data StcSolveImplCtx pos = StcSolveImplCtx
  { _dataScope :: [(G.TyName, G.Data pos)],
    _engineConfig :: EngineConfig
  }
  deriving (Show, Eq, Ord)

data StcSolveImplEnv pos = StcSolveImplEnv
  { _engineEnv :: EngineEnv
  }
  deriving (Show, Eq, Ord)

instance Pretty (StcSolveImplEnv pos) where
  pPrint env =
    hang "Solver implemenetation environment:" 4 $
      bullets
        [ hang "engine environment:" 4 $ pPrint env._engineEnv
        ]

data StcSolveImplErr pos
  = CatastrophicCgStcSolveErr Msg
  | StagnationStcSolveErr [Goal]
  | CgStcSolveErr CgE.Error EngineEnv EngineTrace
  deriving (Show, Eq, Ord)

instance Pretty (StcSolveImplErr pos) where
  pPrint (CatastrophicCgStcSolveErr msg) = "Catastrophic Chronolog error: " <+> pPrint msg
  pPrint (StagnationStcSolveErr goals) = "Stagnation error: " <+> hang "Suspended goals that couldn't be refined:" 4 (bullets (pPrint <$> goals))
  pPrint (CgStcSolveErr err _env _tr) = "Chronolog error: " <+> pPrint err

makeLenses ''StcSolveImplCtx
makeLenses ''StcSolveImplEnv

type StcSolveImplT pos m =
  ReaderT
    (StcSolveImplCtx pos)
    ( StateT
        (StcSolveImplEnv pos)
        ( ExceptT
            (StcSolveImplErr pos)
            ( ListT
                ( WriterT
                    EngineTrace
                    m
                )
            )
        )
    )

--------------------------------------------------------------------------------
-- Solver Algorithm
--------------------------------------------------------------------------------

solveOuter :: forall pos m. (MonadWriter [Msg] m) => StcSolveImplT pos m ()
solveOuter = do
  lift . lift . lift . lift . lift $ tell [Msg.mk 0 $ hang "solveOuter" 4 mempty]
  solveInner

  -- drain suspendedGoals
  suspendedGoals <- gets (view (engineEnv . to CgE.suspendedGoals))
  engineEnv %= \env -> env {CgE.suspendedGoals = []}

  let resumeGoal :: Goal -> StateT Bool (StcSolveImplT pos m) ()
      resumeGoal goal = do
        lift . lift . lift . lift . lift . lift $ tell [Msg.mk 0 $ hang "resumeGoal" 4 $ pPrint goal]
        lift $ engineEnv %= \env -> env {CgE.activeGoals = goal : env.activeGoals}

      addSubst :: Var -> Expr -> StateT Bool (StcSolveImplT pos m) ()
      addSubst x e = do
        lift . lift . lift . lift . lift . lift $ tell [Msg.mk 0 $ hang "addSubst" 4 $ pPrint x <+> " := " <+> pPrint e]
        put True
        lift $ engineEnv %= \env -> (env {CgE.sigma = let Cg.Subst s = env.sigma in Cg.Subst (s & Map.insert x e)} :: EngineEnv)

      phase :: (Goal -> Maybe (StateT Bool (StcSolveImplT pos m) ())) -> StateT Bool (StcSolveImplT pos m) ()
      phase k = do
        suspendedGoals & traverse_ \goal ->
          get >>= \case
            True -> do
              -- already made progres, so don't do anything else yet
              return ()
            False -> sequence_ $ k goal

  progress <- flip execStateT False do
    -- R <: X refined by X := R
    phase \case
      goal | Subtype _ (OmegaTy rho) (Cg.VarExpr x) <- goal.atom -> Just do
        addSubst x (OmegaTy rho)
        resumeGoal goal
      _ -> Nothing
    -- X <: R refined by X := R
    phase \case
      goal | Subtype _ (Cg.VarExpr x) (OmegaTy rho) <- goal.atom -> Just do
        addSubst x (OmegaTy rho)
        resumeGoal goal
      _ -> Nothing
    -- D <: X refined by X := D
    phase \case
      goal | Subtype _ (DatTy delta) (Cg.VarExpr x) <- goal.atom -> Just do
        addSubst x (DatTy delta)
        resumeGoal goal
      _ -> Nothing
    -- D A <: X refined by X := D A
    phase \case
      goal | Subtype _ (FAppTy delta alpha) (Cg.VarExpr x) <- goal.atom -> Just do
        addSubst x (FAppTy delta alpha)
        resumeGoal goal
      _ -> Nothing
    -- X <: D A refined by X := D A
    phase \case
      goal | Subtype _ (Cg.VarExpr x) (FAppTy delta alpha) <- goal.atom -> Just do
        addSubst x (FAppTy delta alpha)
        resumeGoal goal
      _ -> Nothing
    -- X <: D refined by X := D
    phase \case
      goal | Subtype _ (Cg.VarExpr x) (DatTy delta) <- goal.atom -> Just do
        addSubst x (DatTy delta)
        resumeGoal goal
      _ -> Nothing
    -- X <: Y refined by X := Y
    phase \case
      goal | Subtype _ (Cg.VarExpr x) (Cg.VarExpr y) <- goal.atom -> Just do
        addSubst x (Cg.VarExpr y)
        resumeGoal goal
      _ -> Nothing

    return ()

  -- apply new substitution to all goals
  do
    sigma <- gets (view (engineEnv . to (\env -> env.sigma)))
    engineEnv %= CgE.substEnv sigma

  done <- gets (view (engineEnv . to CgE.activeGoals . to null))

  unless (progress || done) $ throwError (StagnationStcSolveErr suspendedGoals)

  unless done solveOuter

-- | Repeat solveInnerStep until there are no more active goals.
solveInner :: (MonadWriter [Msg] m) => StcSolveImplT pos m ()
solveInner = do
  lift . lift . lift . lift . lift $ tell [Msg.mk 0 $ hang "solveInner" 4 mempty]
  solveInnerStep
  env <- gets _engineEnv
  unless (null env.activeGoals) solveInner

solveInnerStep :: (MonadWriter [Msg] m) => StcSolveImplT pos m ()
solveInnerStep = do
  lift . lift . lift . lift . lift $ tell [Msg.mk 0 $ hang "solveInnerStep" 4 mempty]
  cfg <- asks _engineConfig
  env <- gets _engineEnv
  result :: (Either Msg (Either (CgE.Error, EngineEnv) [EngineEnv], EngineTrace), [Msg]) <-
    CgE.runEnv cfg env
      & runWriterT
      & runExceptT
      & runWriterT
  case result of
    (Left errMsg, msgs) -> do
      lift . lift . lift . lift . lift $ tell msgs
      throwError $ CatastrophicCgStcSolveErr errMsg
    (Right (Left (err, env'), tr), msgs) -> do
      lift . lift . lift . lift . lift $ tell msgs
      throwError $ CgStcSolveErr err env' tr
    (Right (Right envs, tr), msgs) -> do
      lift . lift . lift . lift $ tell tr
      lift . lift . lift . lift . lift $ tell msgs
      env' <- lift . lift . lift $ ListT.fromFoldable envs
      engineEnv .= env'
