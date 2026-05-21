{- HLINT ignore "Use newtype instead of data" -}

module Algesub.SubtypeSolving.Impl where

import Algesub.Chronolog
import Algesub.Grammar qualified as G
import Algesub.Utility (unlessM)
import Chronolog.Common.Msg (Msg)
import Chronolog.Engine qualified as Cg
import Control.Lens (makeLenses, to, view, (.=))
import Control.Monad (unless)
import Control.Monad.Except (ExceptT, MonadError (throwError), runExceptT)
import Control.Monad.Reader (ReaderT, asks)
import Control.Monad.State (StateT, gets)
import Control.Monad.Trans (lift)
import Control.Monad.Writer (WriterT, runWriterT, tell)
import Data.Function ((&))
import ListT (ListT)
import ListT qualified
import Text.PrettyPrint (hang, text, (<+>))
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
  | CgStcSolveErr Cg.Error EngineEnv EngineTrace
  deriving (Show, Eq, Ord)

instance Pretty (StcSolveImplErr pos) where
  pPrint (CatastrophicCgStcSolveErr msg) = "Catastrophic Chronolog error: " <+> pPrint msg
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
                    ( WriterT
                        [Msg]
                        m
                    )
                )
            )
        )
    )

--------------------------------------------------------------------------------
-- Solver Algorithm
--------------------------------------------------------------------------------

solveOuter :: (Monad m) => StcSolveImplT pos m ()
solveOuter = do
  solveInner
  -- TODO: process suspended goals
  unlessM (gets (view (engineEnv . to Cg.activeGoals . to null))) solveOuter

-- | Repeat solveInnerStep until there are no more active goals.
solveInner :: (Monad m) => StcSolveImplT pos m ()
solveInner = do
  solveInnerStep
  env <- gets _engineEnv
  unless (null env.activeGoals) solveInner

solveInnerStep :: (Monad m) => StcSolveImplT pos m ()
solveInnerStep = do
  cfg <- asks _engineConfig
  env <- gets _engineEnv
  result :: (Either Msg (Either (Cg.Error, EngineEnv) [EngineEnv], EngineTrace), [Msg]) <-
    Cg.runEnv cfg env
      & runWriterT
      & runExceptT
      & runWriterT
  case result of
    (Left errMsg, msgs) -> do
      lift $ lift $ lift $ lift $ lift $ tell msgs
      throwError $ CatastrophicCgStcSolveErr errMsg
    (Right (Left (err, env'), tr), msgs) -> do
      lift $ lift $ lift $ lift $ lift $ tell msgs
      throwError $ CgStcSolveErr err env' tr
    (Right (Right envs, tr), msgs) -> do
      lift $ lift $ lift $ lift $ tell tr
      lift $ lift $ lift $ lift $ lift $ tell msgs
      env' <- lift $ lift $ lift $ ListT.fromFoldable envs
      engineEnv .= env'
