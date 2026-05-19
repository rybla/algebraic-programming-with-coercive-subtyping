{- HLINT ignore "Use newtype instead of data" -}

module Algesub.SubtypeSolving where

import Algesub.Grammar
import Data.Map (Map)

-- | Solve a collection of constraints, where a solution is a placement of coercions into the original term such that the term is checkable without subtyping.
solveConstraints :: [Constraint pos] -> Map pos (Coercion pos)
solveConstraints _cs = undefined
