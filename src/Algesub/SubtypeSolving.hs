{- HLINT ignore "Use newtype instead of data" -}

module Algesub.SubtypeSolving where

import Algesub.Grammar
import Data.Map (Map)

data StcSolveCtx pos = StcSolveCtx
  { _dataScope :: [(TyName, Data pos)]
  }

data StcSolveEnv pos = StcSolveEnv {}

data StcSolveErr pos

type StcSolveT pos m = m

-- TODO: translate constraints to Chronolog
-- TODO: include subtyping rules as Chronolog assumptions
-- TODO: run Chronolog

type Solution pos = Map pos (Coercion pos)

-- | Solve a collection of constraints, where a solution is a placement of
-- coercions into the original term such that the term is checkable without
-- subtyping.
solveConstraints :: (Monad m) => [Constraint pos] -> StcSolveT pos m (Solution pos)
solveConstraints _cs = undefined
