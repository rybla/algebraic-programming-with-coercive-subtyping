{- HLINT ignore "Use newtype instead of data" -}

module Algesub.SubtypeSolving where

import Algesub.Chronolog
import Algesub.Grammar qualified as G
import Algesub.SubtypeSolving.Common
import Algesub.SubtypeSolving.Impl (StcSolveImplErr)
import Chronolog.Common.Msg (Msg)
import Chronolog.Engine qualified as Cg
import Chronolog.Grammar qualified as Cg
import Control.Lens (makeLenses)
import Control.Monad.Except (ExceptT)
import Control.Monad.Reader (ReaderT)
import Control.Monad.State (StateT)
import Data.Function ((&))

-- [x] translate constraints to Chronolog
-- [ ] include subtyping rules as Chronolog assumptions
-- [x] run Chronolog

--------------------------------------------------------------------------------
-- Types
--------------------------------------------------------------------------------

data StcSolveCtx pos = StcSolveCtx
  { _dataScope :: [(G.TyName, G.Data pos)]
  }

data StcSolveEnv pos = StcSolveImplEnv {}

data StcSolveErr pos
  = ImplStcSolveErr (StcSolveImplErr pos)

makeLenses ''StcSolveCtx
makeLenses ''StcSolveEnv

type StcSolveT pos m =
  ReaderT
    (StcSolveCtx pos)
    ( StateT
        (StcSolveEnv pos)
        ( ExceptT
            (StcSolveErr pos)
            m
        )
    )

--------------------------------------------------------------------------------
-- Solve
--------------------------------------------------------------------------------

-- | Solve a collection of constraints, where a solution is a placement of
-- coercions into the original term such that the term is checkable without
-- subtyping.
solve :: [G.Constraint pos] -> StcSolveT pos m (Solution pos)
solve cs = undefined

--------------------------------------------------------------------------------
-- Chronolog Rules
--------------------------------------------------------------------------------

rules :: (Monad m) => StcSolveT pos m [Rule]
rules = do
  return
    [ mkRule
        ("Roll" & Cg.RuleName)
        [Subtype "X" (DatTy "D") "pos" "cc" & mkHyp]
        (Subtype (RollCoercion "cc") "pos" (FAppTy "D" "X") "D")
        id
    ]
