{- HLINT ignore "Eta reduce" -}
{- HLINT ignore "Use camelCase" -}
{- HLINT ignore "Redundant $" -}
{-# OPTIONS_GHC -Wno-missing-signatures #-}

module Test.Algesub.Ex1 (spec) where

import Algesub.Grammar
import Algesub.SubtypeInferring qualified as SubtypeInferring
import Algesub.SubtypeSolving qualified as SubtypeSolving
import Algesub.SubtypeSolving.Common (Solution)
import Algesub.Utility (pPrintMap)
import Chronolog.Engine (Gas (FiniteGas))
import Control.Monad (unless)
import Control.Monad.Except (ExceptT, MonadError (throwError), runExceptT, throwError)
import Control.Monad.Reader (ReaderT (runReaderT))
import Control.Monad.State (StateT (runStateT), evalStateT)
import Control.Monad.Writer (MonadWriter (tell), WriterT (runWriterT))
import Data.Function ((&))
import Data.Map qualified as Map
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertFailure, testCase)
import Text.PrettyPrint (Doc, hang, render, vcat, (<+>))
import Text.PrettyPrint.HughesPJClass (Pretty (pPrint))
import Utility (bullets)

type Pos = Int

f1 = "f1" :: TmName

x1 = "x1" :: TmName

x2 = "x2" :: TmName

nat = "Nat" :: TyName

initialStcInferCtx :: SubtypeInferring.StcInferCtx Pos
initialStcInferCtx =
  SubtypeInferring.StcInferCtx
    { _termScope =
        [ (f1, arr (dat nat) (dat nat)),
          (x1, dat nat),
          (x2, fapp nat (dat nat))
        ]
    }

initialStcInferEnv :: SubtypeInferring.StcInferEnv pos
initialStcInferEnv =
  SubtypeInferring.StcInferEnv
    { _tyVarCount = 0,
      _constraints = []
    }

initialStcSolveCtx :: SubtypeSolving.StcSolveCtx Pos
initialStcSolveCtx =
  SubtypeSolving.StcSolveCtx
    { _dataScope =
        [ ( nat,
            Data
              (TyVar 0)
              [ DataVariant "zero" [],
                DataVariant "suc" [VarTy (TyVar 0)]
              ]
          )
        ],
      _initialGas = FiniteGas 50
    }

initialStcSolveEnv :: SubtypeSolving.StcSolveEnv Pos
initialStcSolveEnv = SubtypeSolving.StcSolveEnv {}

--------------------------------------------------------------------------------
-- Computations
--------------------------------------------------------------------------------

type T m = ExceptT Doc (WriterT [Doc] m)

runT :: T IO a -> IO a
runT m =
  m & runExceptT & runWriterT >>= \case
    (Left err, logs) ->
      assertFailure . render $
        hang "Error" 4 $
          vcat
            [ hang "Logs:" 4 $ vcat $ fmap (<> "\n") logs,
              hang "Error:" 4 $ err
            ]
    (Right a, _logs) -> return a

infer :: (Monad m) => Tm a -> T m (Ty, SubtypeInferring.StcInferEnv Pos)
infer pre_a = do
  a <- pre_a & annotateIntPos & flip evalStateT 0
  tyResult <-
    SubtypeInferring.infer a
      & flip runReaderT initialStcInferCtx
      & flip runStateT initialStcInferEnv
      & runExceptT

  (ty, env) <- case tyResult of
    Left err -> throwError . pPrint $ err
    Right (ty', env) -> return (ty', env)

  return (ty, env)

check :: (Monad m) => Tm a -> Ty -> T m (SubtypeInferring.StcInferEnv Pos)
check pre_a ty = do
  a <- pre_a & annotateIntPos & flip evalStateT 0
  tyResult <-
    SubtypeInferring.check ty a
      & flip runReaderT initialStcInferCtx
      & flip runStateT initialStcInferEnv
      & runExceptT

  (_, env) <- case tyResult of
    Left err -> throwError . pPrint $ err
    Right (ty', env) -> return (ty', env)

  return env

checkAndSolve :: (Monad m) => Tm a -> Ty -> T m (Solution Pos)
checkAndSolve pre_a alpha = do
  env <- check pre_a alpha
  tell [hang "constraints:" 4 $ bullets (pPrint <$> env._constraints)]

  result <-
    SubtypeSolving.solve env._constraints
      & flip runReaderT initialStcSolveCtx
      & flip runStateT initialStcSolveEnv
      & runExceptT
      & runWriterT

  solution <- case result of
    (Left err, msgs) -> do
      throwError $
        vcat
          [ "Failed to solve constraints:",
            hang "Messages" 4 $ vcat (pPrint <$> msgs),
            hang "Error:" 4 $ pPrint err
          ]
    (Right (solution, _env), _msgs) -> return solution

  tell [pPrintMap "solution" solution]

  return solution

testCase_infer :: Tm a -> Ty -> TestTree
testCase_infer pre_a alpha = testCase (render $ "infer" <+> pPrint pre_a <+> ":" <+> pPrint alpha) do
  (alpha', _env) <- infer pre_a & runT
  unless (alpha' == alpha) . assertFailure . render $
    hang "Inferred type does not match expected type" 4 . vcat $
      [ "Inferred type:" <+> pPrint alpha',
        "Expected type:" <+> pPrint alpha
      ]

testCase_checkAndSolve :: Tm a -> Ty -> Solution Pos -> TestTree
testCase_checkAndSolve pre_a alpha sol = testCase (render $ "checkAndSolve" <+> pPrint pre_a <+> ":" <+> pPrint alpha) do
  sol' <- checkAndSolve pre_a alpha & runT
  unless (sol' == sol) . assertFailure . render $
    hang "Found solution doesn't match expected solution" 4 . vcat $
      [ pPrintMap "Found solution" sol',
        pPrintMap "Expected solution" sol
      ]

spec :: TestTree
spec =
  testGroup "Ex1" $
    [ testGroup "infer" $
        [ testCase_infer
            (lam "x" (dat nat) (var "x"))
            (arr (dat nat) (dat nat))
        ],
      testGroup "solve" $
        [ testCase_checkAndSolve (var x1) (dat nat) (Map.fromList [(0, idData nat)]),
          testCase_checkAndSolve (app (var f1) (var x1)) (dat nat) (Map.fromList [(0, idData nat)])
        ]
    ]

-- Ty

fapp f alpha = FAppTy f alpha

arr alpha beta = ArrTy alpha beta

alg delta xi = AlgTy delta xi

dat delta = DatTy delta

omegaTy rho = OmegaTy rho

varTy x = VarTy (TyVar x)

-- Tm

var x = VarTm () x

lam x alpha b = LamTm () x alpha b

app f a = AppTm () f a

omega delta xi rho f x b = OmegaTm () delta xi rho f x b

let_ x alpha a b = LetTm () x alpha a b

coercion cc a = CoercionTm () cc a

-- Coercion

cata delta xi = CataCoercion delta xi

roll delta cc = RollCoercion delta cc

unroll delta cc = UnrollCoercion delta cc

cov delta cc = CovariantCoercion delta cc

idData delta = IdDataCoercion delta

idOmega rho = IdOmegaCoercion rho
