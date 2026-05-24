{- HLINT ignore "Use newtype instead of data" -}
{- HLINT ignore "Use ||" -}

module Algesub.SubtypeSolving where

import Algesub.Chronolog qualified as AsCg
import Algesub.Grammar (getPos)
import Algesub.Grammar qualified as G
import Algesub.SubtypeSolving.Common
import Algesub.SubtypeSolving.Impl qualified as Impl
import Algesub.Utility (pPrintMap)
import Chronolog.Common.Msg (Msg)
import Chronolog.Common.Msg qualified as Msg
import Chronolog.Engine qualified as Cg
import Chronolog.Grammar qualified as Cg
import Control.Lens (makeLenses)
import Control.Monad.Except (ExceptT, MonadError (throwError), runExceptT)
import Control.Monad.Reader (ReaderT (runReaderT), ask)
import Control.Monad.State (StateT, execStateT)
import Control.Monad.Writer (MonadWriter, WriterT (runWriterT), tell)
import Data.Either (partitionEithers)
import Data.Foldable (foldlM)
import Data.Function ((&))
import Data.Map (Map)
import Data.Map qualified as Map
import ListT qualified
import Text.PrettyPrint (hang, quotes, text, vcat, (<+>))
import Text.PrettyPrint.HughesPJClass (Pretty (pPrint))
import Utility (bullets)

--------------------------------------------------------------------------------
-- Types
--------------------------------------------------------------------------------

data StcSolveCtx pos = StcSolveCtx
  { _dataScope :: Map G.TyName G.Data,
    _initialGas :: Cg.Gas
  }

data StcSolveEnv pos = StcSolveEnv {}

data StcSolveErr pos
  = ImplErrStcSolveErr [Impl.StcSolveImplErr pos]
  | AmbiguousStcSolveErr [(Impl.StcSolveImplEnv pos, G.Solution pos)]
  | DecodingCoercionStcSolveErr String AsCg.Expr
  | UnsolvedCoercionStcSolveErr AsCg.Subst AsCg.Var (G.IxConstraint pos)
  deriving (Show, Eq, Ord)

instance (Pretty pos) => Pretty (StcSolveErr pos) where
  pPrint (ImplErrStcSolveErr errs) =
    hang "Implementation errors: " 4 $
      bullets (fmap pPrint errs)
  pPrint (AmbiguousStcSolveErr results) =
    hang "Ambiguous solutions: " 4 $
      bullets
        ( fmap
            ( \(env, sol) ->
                vcat
                  [ hang "Environment:" 4 $ pPrint env,
                    pPrintMap "Solution:" sol
                  ]
            )
            results
        )
  pPrint (DecodingCoercionStcSolveErr sort e) =
    hang "Decoding coercion error:" 4 $
      "When attempting to decode an expression at sort" <+> quotes (text sort) <+> ", encountered the expression" <+> pPrint e
  pPrint (UnsolvedCoercionStcSolveErr sigma x (i, c)) =
    hang "Unsolved coercion: " 4 $
      bullets
        [ "sigma:" <+> pPrint sigma,
          "x:" <+> pPrint x,
          ("constraint #" <> pPrint i <> ":") <+> pPrint c
        ]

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
solve ::
  (MonadWriter [Msg] m, Show pos, Ord pos) =>
  [G.Constraint pos] ->
  StcSolveT pos m (G.Solution pos)
solve cs = do
  tell
    [ Msg.mk 0 $
        hang "solve" 4 . vcat $
          [ hang "cs:" 4 $ bullets $ fmap pPrint cs
          ]
    ]
  let ics = cs & zip [0 ..]
  ctx0 <- ask
  -- env0 <- get
  rules <- mkRules
  let goals = ics & fmap \ic@(i, _) -> AsCg.mkRequiredGoal (toAtomFromConstraint ic) i
  tell
    [ Msg.mk 0 $
        hang "goals:" 4 . bullets $
          fmap pPrint goals
    ]
  let cfg =
        Cg.Config
          { initialGas = ctx0._initialGas,
            rules = rules,
            goals = goals,
            -- TODO: real suspend function
            shouldSuspend = \case
              Cg.Goal (Subtype _cc alpha beta) _ _ ->
                let viceVersa f g = (f alpha && g beta) || (g alpha && f beta)
                 in or
                      [ isVarTy alpha && isVarTy beta,
                        -- isVarTy `viceVersa` isOmegaTy, -- TODO: remove this since R doesn't have structure
                        isVarTy `viceVersa` isDatTy,
                        isVarTy `viceVersa` isFAppTy
                      ]
              _ -> False,
            exprAliases = [],
            strategy = Cg.DepthFirstStrategy Cg.defaultDepthFirstStrategyOpts,
            useIndexing = False
          }
  result <-
    Impl.solveOuter
      & flip
        runReaderT
        Impl.StcSolveImplCtx
          { _dataScope = ctx0._dataScope,
            _engineConfig = cfg
          }
      & flip
        execStateT
        Impl.StcSolveImplEnv
          { _engineEnv = Cg.mkEnv cfg
          }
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
        [] -> throwError $ ImplErrStcSolveErr errs
        [env] -> return env
        _ -> do
          sols <- envs & traverse \env -> decodeCgSubst env._engineEnv.sigma ics
          throwError $ AmbiguousStcSolveErr (envs `zip` sols)

  decodeCgSubst env._engineEnv.sigma ics

decodeCgSubst ::
  (Ord pos, Monad m, Show pos) =>
  AsCg.Subst ->
  [G.IxConstraint pos] ->
  StcSolveT pos m (G.Solution pos)
decodeCgSubst (Cg.Subst sigma) =
  flip foldlM Map.empty \sol ic@(_, c) ->
    let x = fromIxConstraintToVar ic
        p = getPos c
     in case sigma & Map.lookup x of
          Nothing ->
            throwError $ UnsolvedCoercionStcSolveErr (Cg.Subst sigma) x ic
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
        [Subtype "cc" "X" (DatTy "D") & AsCg.mkHyp]
        (Subtype (RollCoercion "D" "cc") (FAppTy "D" "X") (DatTy "D"))
        id,
      AsCg.mkRule
        ("IdData" & Cg.RuleName)
        []
        (Subtype (IdDataCoercion "D") (DatTy "D") (DatTy "D"))
        id,
      AsCg.mkRule
        ("IdOmega" & Cg.RuleName)
        []
        (Subtype (IdOmegaCoercion "D") (OmegaTy "R") (OmegaTy "R"))
        id,
      AsCg.mkRule
        ("SubArr" & Cg.RuleName)
        [ Subtype "ccX" "X'" "X" & AsCg.mkHyp,
          Subtype "ccY" "Y" "Y'" & AsCg.mkHyp
        ]
        (Subtype (SubArrCoercion "ccX" "ccY") (ArrTy "X" "Y") (ArrTy "X'" "Y'"))
        id,
      AsCg.mkRule
        ("Cov" & Cg.RuleName)
        [Subtype "cc" "X" "Y" & AsCg.mkHyp]
        (Subtype (CovCoercion "D" "cc") (FAppTy "D" "X") (FAppTy "D" "Y"))
        id
    ]
