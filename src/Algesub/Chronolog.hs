module Algesub.Chronolog where

import Chronolog.Engine qualified as Cg
import Chronolog.Grammar qualified as Cg
import Data.Function ((&))
import Data.String (IsString, fromString)

--------------------------------------------------------------------------------
-- Chronolog "functor module instantiation"
--------------------------------------------------------------------------------

type A = String

type C = String

-- TODO: does this need to be a datatype that distinguishes between metavars and type vars?
newtype V = V String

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
