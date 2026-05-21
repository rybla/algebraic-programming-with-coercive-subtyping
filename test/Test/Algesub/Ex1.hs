{- HLINT ignore "Eta reduce" -}
{- HLINT ignore "Use camelCase" -}
{- HLINT ignore "Redundant $" -}
{-# OPTIONS_GHC -Wno-missing-signatures #-}

module Test.Algesub.Ex1 (spec) where

import Algesub.Grammar
import Algesub.SubtypeInferring qualified as SubtypeInferring
import Algesub.SubtypeSolving qualified as SubtypeSolving
import Chronolog.Engine (Gas (FiniteGas))
import Control.Monad.Except (runExceptT)
import Control.Monad.Reader (ReaderT (runReaderT))
import Control.Monad.State (StateT (runStateT), evalStateT)
import Control.Monad.Writer (WriterT (runWriterT))
import Data.Function ((&))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertFailure, testCase, (@?=))
import Text.PrettyPrint (render, (<+>))
import Text.PrettyPrint.HughesPJClass (Pretty (pPrint))

f1 = "f1" :: TmName

x1 = "x1" :: TmName

initialStcInferCtx :: SubtypeInferring.StcInferCtx Int
initialStcInferCtx =
  SubtypeInferring.StcInferCtx
    { _termScope =
        [ (f1, arr (dat "Nat") (dat "Nat")),
          (x1, dat "Nat")
        ]
    }

initialStcInferEnv :: SubtypeInferring.StcInferEnv pos
initialStcInferEnv =
  SubtypeInferring.StcInferEnv
    { _tyVarCount = 0,
      _constraints = []
    }

initialStcSolveCtx :: SubtypeSolving.StcSolveCtx Int
initialStcSolveCtx =
  SubtypeSolving.StcSolveCtx
    { _dataScope =
        [ ( "Nat",
            Data
              (TyVar 0)
              [ DataVariant "zero" [],
                DataVariant "suc" [VarTy (TyVar 0)]
              ]
          )
        ],
      _initialGas = FiniteGas 100
    }

initialStcSolveEnv :: SubtypeSolving.StcSolveEnv Int
initialStcSolveEnv = SubtypeSolving.StcSolveEnv {}

infer :: Tm a -> IO (Ty, SubtypeInferring.StcInferEnv Int)
infer pre_a = do
  a <- pre_a & annotateIntPos & flip evalStateT 0
  tyResult <-
    SubtypeInferring.infer a
      & flip runReaderT initialStcInferCtx
      & flip runStateT initialStcInferEnv
      & runExceptT

  (ty, env) <- case tyResult of
    Left err -> assertFailure . render . pPrint $ err
    Right (ty', env) -> return (ty', env)

  return (ty, env)

check :: Ty -> Tm a -> IO (SubtypeInferring.StcInferEnv Int)
check ty pre_a = do
  a <- pre_a & annotateIntPos & flip evalStateT 0
  tyResult <-
    SubtypeInferring.check ty a
      & flip runReaderT initialStcInferCtx
      & flip runStateT initialStcInferEnv
      & runExceptT

  (_, env) <- case tyResult of
    Left err -> assertFailure . render . pPrint $ err
    Right (ty', env) -> return (ty', env)

  return env

testCase_infer :: Tm a -> Ty -> TestTree
testCase_infer pre_a ty = testCase (render $ "infer" <+> pPrint pre_a <+> ":" <+> pPrint ty) do
  (ty', _env) <- infer pre_a
  ty' @?= ty

spec :: TestTree
spec =
  testGroup "Ex1" $
    [ testGroup "infer" $
        [ testCase_infer
            (lam "x" (dat "Nat") (var "x"))
            (arr (dat "Nat") (dat "Nat"))
        ],
      testGroup "solve" $
        [ testCase "ex1" do
            let pre_a = coercion (unroll "Nat" (idData "Nat")) (var x1)
            env <- check (dat "Nat") pre_a

            putStrLn . render $ "constraints =" <+> foldMap (("\n    • " <>) . pPrint) env._constraints

            result <-
              SubtypeSolving.solve env._constraints
                & flip runReaderT initialStcSolveCtx
                & flip runStateT initialStcSolveEnv
                & runExceptT
                & runWriterT

            -- (Either (StcSolveErr Int) (Solution Int, StcSolveEnv Int), [Msg])
            solution <- case result of
              (Left err, _msgs) -> assertFailure . render . pPrint $ err
              (Right (solution, _env), _msgs) -> return solution

            putStrLn $ "solution = " <> show solution

            return (),
          testCase "ex2" do
            -- let pre_a = app (var f1) (var x1)
            -- (ty, env) <- infer pre_a

            -- putStrLn $ "ty = " <> pPrint ty
            -- putStrLn $ "constraints = " <> foldMap (("\n    • " <>) . pPrint) env._constraints

            return ()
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

cata delta xi  = CataCoercion delta xi 

roll delta cc = RollCoercion delta cc 

unroll delta cc = UnrollCoercion delta cc 

cov delta cc = CovariantCoercion delta cc

idData delta = IdDataCoercion delta 

idOmega rho = IdOmegaCoercion rho
