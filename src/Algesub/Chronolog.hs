module Algesub.Chronolog where

import Chronolog.Common.Msg qualified as Cg
import Chronolog.Engine qualified as Cg
import Chronolog.Grammar qualified as Cg
import Control.Monad.Except (runExceptT)
import Control.Monad.Reader (runReaderT)
import Control.Monad.State (StateT (runStateT))
import Control.Monad.Writer (WriterT (runWriterT))
import Data.Function ((&))
import Data.String (IsString, fromString)
import ListT qualified
import Text.PrettyPrint.HughesPJClass (Pretty)

--------------------------------------------------------------------------------
-- Chronolog "functor module instantiation"
--------------------------------------------------------------------------------

type A = String

type C = String

-- TODO: does this need to be a datatype that distinguishes between metavars and type vars?
newtype V = V String
  deriving (Show, Eq, Ord, Pretty)

instance IsString V where
  fromString = V

type EngineConfig = Cg.Config A C V

type EngineTrace = Cg.Trace A C V

type EngineEnv = Cg.Env A C V

type Expr = Cg.Expr C V

type Rule = Cg.Rule A C V

type Hyp = Cg.Hyp A C V

type Atom = Cg.Atom A C V

type Goal = Cg.Goal A C V

type Var = Cg.Var V

type ExprAlias = Cg.ExprAlias C V

type Subst = Cg.Subst C V

type RuleOpts = Cg.RuleOpts A C V

mkRule :: Cg.RuleName -> [Hyp] -> Atom -> (RuleOpts -> RuleOpts) -> Rule
mkRule rn hs a f_opts = Cg.mkRule rn hs a & setRuleOpts f_opts

setRuleOpts :: (RuleOpts -> RuleOpts) -> Rule -> Rule
setRuleOpts f_opts r = r {Cg.ruleOpts = f_opts r.ruleOpts}

mkAtom :: A -> [Expr] -> Atom
mkAtom = Cg.Atom

mkHyp :: Atom -> Hyp
mkHyp a = Cg.GoalHyp $ Cg.mkHypGoal a

mkRequiredGoal :: Atom -> Int -> Goal
mkRequiredGoal atom goalIndex =
  Cg.Goal
    { atom,
      goalOpts = Cg.defaultGoalOpts {Cg.requiredGoalOpt = True},
      goalIndex = Just goalIndex
    }

type SolverT m = Cg.T A C V m

runSolverT ::
  (Monad m) =>
  EngineConfig ->
  EngineEnv ->
  Cg.Gas ->
  SolverT m a ->
  m
    ( Either
        Cg.Msg
        ( Either
            (Cg.Error, Cg.Env A C V)
            ([(a, Cg.Env A C V)], Cg.Gas),
          Cg.Trace A C V
        ),
      [Cg.Msg]
    )
runSolverT cfg env g m =
  m
    & flip runReaderT (Cg.Ctx cfg)
    & flip runStateT env
    & ListT.toList
    & flip runStateT g
    & runExceptT
    & runWriterT
    & runExceptT
    & runWriterT
