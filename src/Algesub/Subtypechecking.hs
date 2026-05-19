module Algesub.Subtypechecking where

import Algesub.Grammar
import Data.Map (Map)

-- | Subtypechecking constraint.
data Constraint pos
  = -- | A constraint of the form `alpha <: beta` that implies a coercion at the specified position.
    Constraint pos (Ty pos) (Ty pos)

-- | Collect the constraints that enforce that type `a` is assignable to term `t`.
collectConstraints :: Ty pos -> Tm pos -> [Constraint pos]
collectConstraints _a _t = undefined

-- | Solve a collection of constraints, where a solution is a placement of coercions into the original term such that the term is checkable without subtyping.
solveConstraints :: [Constraint pos] -> Map pos (Coercion pos)
solveConstraints _cs = undefined
