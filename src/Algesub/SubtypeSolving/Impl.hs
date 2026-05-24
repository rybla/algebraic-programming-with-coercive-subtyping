{- HLINT ignore "Use newtype instead of data" -}
{-# OPTIONS_GHC -Wno-ambiguous-fields #-}

module Algesub.SubtypeSolving.Impl where

import Algesub.Chronolog
import Algesub.Grammar qualified as G
import Algesub.SubtypeSolving.Common
import Algesub.Utility (pPrintMap)
import Chronolog.Common.Msg (Msg)
import Chronolog.Common.Msg qualified as Msg
import Chronolog.Engine qualified as Cg
import Chronolog.Grammar qualified as Cg
import Control.Lens (makeLenses, to, view, (%=), (.=))
import Control.Monad (unless)
import Control.Monad.Except (ExceptT, MonadError (throwError), liftEither, runExceptT)
import Control.Monad.Reader (ReaderT, asks)
import Control.Monad.State (StateT, gets)
import Control.Monad.Trans (lift)
import Control.Monad.Writer (MonadWriter, WriterT, runWriterT, tell)
import Data.Foldable (traverse_)
import Data.Function ((&))
import Data.Map (Map)
import Data.Map qualified as Map
import ListT (ListT)
import ListT qualified
import Text.PrettyPrint (hang, vcat, (<+>))
import Text.PrettyPrint.HughesPJClass (Pretty (pPrint))
import Utility (bullets)

data StcSolveImplCtx pos = StcSolveImplCtx
  { _dataScope :: Map G.TyName G.Data,
    _engineConfig :: EngineConfig
  }
  deriving (Show, Eq, Ord)

data StcSolveImplEnv pos = StcSolveImplEnv
  { _engineEnv :: EngineEnv
  }
  deriving (Show, Eq, Ord)

instance Pretty (StcSolveImplEnv pos) where
  pPrint env =
    hang "Solver implementation environment:" 4 $
      bullets
        [ hang "engine environment:" 4 $ pPrint env._engineEnv
        ]

data StcSolveImplErr pos
  = CatastrophicCgStcSolveErr Msg
  | StagnationStcSolveErr [Goal]
  | CgStcSolveErr Cg.Error EngineEnv EngineTrace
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

type PsgResult = (Int, Map Var Expr)

type PsgT pos m = ExceptT PsgResult (StcSolveImplT pos m)

--------------------------------------------------------------------------------
-- Solver Algorithm
--------------------------------------------------------------------------------

solveOuter :: forall pos m. (MonadWriter [Msg] m) => StcSolveImplT pos m ()
solveOuter = do
  lift . lift . lift . lift . lift $ tell [Msg.mk 0 $ hang "solveOuter" 4 mempty]

  solveInner

  gets (view (engineEnv . to Cg.suspendedGoals . to null)) >>= \case
    True ->
      lift . lift . lift . lift . lift $
        tell [Msg.mk 0 "all done; no more active goals"]
    False -> do
      suspendedGoals <- gets (view (engineEnv . to Cg.suspendedGoals))

      lift . lift . lift . lift . lift $
        tell
          [ Msg.mk 0 $
              hang "process suspended goals" 4 $
                vcat
                  [ hang "suspendedGoals:" 4 $ bullets $ fmap pPrint suspendedGoals
                  ]
          ]

      let phase :: (Goal -> Maybe (Map Var Expr)) -> PsgT pos m ()
          phase k = do
            suspendedGoals & zip [0 ..] & traverse_ \(i, goal) -> case k goal of
              Nothing -> return ()
              Just s -> liftEither . Left $ (i, s)

      -- TODO: don't have to handle R actually, since not suspended, since doesn't have subtyping structure
      psgResult <- runExceptT do
        -- R <: X refined by X := R
        phase \case
          goal | Subtype _ (OmegaTy rho) (Cg.VarExpr x) <- goal.atom -> Just $ Map.singleton x (OmegaTy rho)
          _ -> Nothing

        -- X <: R refined by X := R
        phase \case
          goal | Subtype _ (Cg.VarExpr x) (OmegaTy rho) <- goal.atom -> Just $ Map.singleton x (OmegaTy rho)
          _ -> Nothing

        -- D <: X refined by X := D
        phase \case
          goal | Subtype _ (DatTy delta) (Cg.VarExpr x) <- goal.atom -> Just $ Map.singleton x (DatTy delta)
          _ -> Nothing

        -- D A <: X refined by X := D A
        phase \case
          goal | Subtype _ (FAppTy delta alpha) (Cg.VarExpr x) <- goal.atom -> Just $ Map.singleton x (FAppTy delta alpha)
          _ -> Nothing

        -- X <: D A refined by X := D A
        phase \case
          goal | Subtype _ (Cg.VarExpr x) (FAppTy delta alpha) <- goal.atom -> Just $ Map.singleton x (FAppTy delta alpha)
          _ -> Nothing

        -- X <: D refined by X := D
        phase \case
          goal | Subtype _ (Cg.VarExpr x) (DatTy delta) <- goal.atom -> Just $ Map.singleton x (DatTy delta)
          _ -> Nothing

        -- X <: Y refined by X := Y
        phase \case
          goal | Subtype _ (Cg.VarExpr x) (Cg.VarExpr y) <- goal.atom -> Just $ Map.singleton x (Cg.VarExpr y)
          _ -> Nothing

        return ()

      (i, s) <- psgResult & either return (const (throwError $ StagnationStcSolveErr suspendedGoals))
      lift . lift . lift . lift . lift $
        tell
          [ Msg.mk 0 $
              hang "result of processing suspended goals:" 4 . vcat $
                [ "refined goal index:" <+> pPrint i,
                  "refined goal:" <+> pPrint (suspendedGoals !! i),
                  pPrintMap "refinement substitution:" s
                ]
          ]
      -- resume all suspended goals
      engineEnv %= \env -> env {Cg.activeGoals = suspendedGoals}
      engineEnv %= Cg.substEnv (Cg.Subst s)

      do
        activeGoals <- gets (view (engineEnv . to Cg.activeGoals))
        lift . lift . lift . lift . lift $
          tell
            [ Msg.mk 0 $
                hang "after processing suspended goals" 4 $
                  vcat
                    [ hang "activeGoals:" 4 $ bullets $ fmap pPrint activeGoals
                    ]
            ]

      solveOuter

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
  result :: (Either Msg (Either (Cg.Error, EngineEnv) [EngineEnv], EngineTrace), [Msg]) <-
    Cg.runEnv cfg env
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
