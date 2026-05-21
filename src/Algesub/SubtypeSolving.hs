{- HLINT ignore "Use newtype instead of data" -}

module Algesub.SubtypeSolving where

import Algesub.Chronolog qualified as AsCg
import Algesub.Grammar (GetPos (getPos))
import Algesub.Grammar qualified as G
import Algesub.SubtypeSolving.Common
import Algesub.SubtypeSolving.Impl qualified as Impl
import Algesub.Utility (ToInt)
import Chronolog.Common.Msg (Msg)
import Chronolog.Engine qualified as Cg
import Chronolog.Grammar qualified as Cg
import Control.Lens (makeLenses)
import Control.Monad.Except (ExceptT, MonadError (throwError), runExceptT)
import Control.Monad.Reader (ReaderT (runReaderT), ask)
import Control.Monad.State (StateT, execStateT, get)
import Control.Monad.Writer (WriterT (runWriterT), tell)
import Data.Either (partitionEithers)
import Data.Foldable (foldlM)
import Data.Function ((&))
import Data.Map qualified as Map
import ListT qualified

-- [x] translate constraints to Chronolog
-- [ ] include subtyping rules as Chronolog assumptions
-- [x] run Chronolog

--------------------------------------------------------------------------------
-- Types
--------------------------------------------------------------------------------

data StcSolveCtx pos = StcSolveCtx
  { _dataScope :: [(G.TyName, G.Data pos)],
    _initialGas :: Cg.Gas
  }

data StcSolveEnv pos = StcSolveImplEnv {}

data StcSolveErr pos
  = FailureStcSolveErr [Impl.StcSolveImplErr pos]
  | AmbiguousStcSolveErr [Impl.StcSolveImplEnv pos]
  | DecodingCoercionStcSolveErr String AsCg.Expr
  | UnsolvedCoercionStcSolveErr (G.Constraint pos)

makeLenses ''StcSolveCtx
makeLenses ''StcSolveEnv

type StcSolveT pos m =
  ReaderT
    (StcSolveCtx pos)
    ( StateT
        (StcSolveEnv pos)
        ( ExceptT
            (StcSolveErr pos)
            ( WriterT
                [Msg]
                m
            )
        )
    )

--------------------------------------------------------------------------------
-- Solve
--------------------------------------------------------------------------------

-- | Solve a collection of constraints, where a solution is a placement of
-- coercions into the original term such that the term is checkable without
-- subtyping.
solve :: (Monad m, IsoExpr pos, Show pos, ToInt pos) => [G.Constraint pos] -> StcSolveT pos m (Solution pos)
solve cs = do
  ctx0 <- ask
  env0 <- get
  rules <- mkRules
  result ::
    ( ( [ Either
            (Impl.StcSolveImplErr pos)
            (Impl.StcSolveImplEnv pos)
        ],
        AsCg.EngineTrace
      ),
      [Msg]
    ) <-
    Impl.solveOuter
      & flip
        runReaderT
        ( Impl.StcSolveImplCtx
            { _dataScope = ctx0._dataScope,
              _engineConfig =
                Cg.Config
                  { initialGas = ctx0._initialGas,
                    rules = rules,
                    goals =
                      cs
                        & zip [0 ..]
                        & fmap \(i, c) -> AsCg.mkRequiredGoal (toAtomFromConstraint c) i,
                    shouldSuspend = undefined,
                    exprAliases = undefined,
                    strategy = undefined,
                    useIndexing = undefined
                  }
            }
        )
      & flip execStateT undefined
      & runExceptT
      & ListT.toList
      & runWriterT
      & runWriterT

  env <- case result of
    ((results, _tr), msgs) -> do
      -- TODO: what to do with `tr`?
      tell msgs
      let (errs, envs) = results & partitionEithers
      case envs of
        [] -> throwError $ FailureStcSolveErr errs
        [env] -> return env
        _ -> throwError $ AmbiguousStcSolveErr envs

  -- TODO: use env._engineEnv.sigma to compute the coercions that go at specific points in the program.

  -- TODO: convert env into a Solution

  return undefined

decodeCgSubst ::
  (Ord pos, IsoExpr pos, Monad m, ToInt pos, Show pos) =>
  AsCg.Subst ->
  [G.Constraint pos] ->
  StcSolveT pos m (Solution pos)
decodeCgSubst (Cg.Subst sigma) =
  flip foldlM Map.empty \sol c ->
    let x = fromConstraintToVar c
        p = getPos c
     in case sigma & Map.lookup x of
          Nothing ->
            throwError $ UnsolvedCoercionStcSolveErr c
          Just e -> do
            cc <- fromExpr e & either (throwError . uncurry DecodingCoercionStcSolveErr) return
            return $ sol & Map.insert p cc

--------------------------------------------------------------------------------
-- Chronolog Rules
--------------------------------------------------------------------------------

mkRules :: (Monad m) => StcSolveT pos m [AsCg.Rule]
mkRules = do
  return
    [ AsCg.mkRule
        ("Roll" & Cg.RuleName)
        [Subtype "X" (DatTy "D") "cc" & AsCg.mkHyp]
        (Subtype (RollCoercion "cc") (FAppTy "D" "X") "D")
        id
    ]
