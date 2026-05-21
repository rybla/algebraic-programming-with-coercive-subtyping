{- HLINT ignore "Eta reduce" -}
{- HLINT ignore "Use camelCase" -}
{- HLINT ignore "Redundant $" -}
{-# OPTIONS_GHC -Wno-missing-signatures #-}

module Test.Algesub.Ex1 (spec) where

import Algesub.Grammar
import Algesub.Pretty (renderPretty)
import Algesub.SubtypeInferring qualified as SubtypeInferring
import Control.Monad.Except (runExceptT)
import Control.Monad.Reader (ReaderT (runReaderT))
import Control.Monad.State (StateT (runStateT), evalStateT)
import Data.Function ((&))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))

f1 = "f1" :: String

x1 = "x1" :: String

infer :: (MonadFail m) => Tm a -> m (Ty, SubtypeInferring.StcInferEnv Int)
infer pre_a = do
  a <- pre_a & annotateIntPos & flip evalStateT 0
  tyResult <-
    SubtypeInferring.infer a
      & flip
        runReaderT
        ( SubtypeInferring.StcInferCtx
            { _termScope =
                [ (TmName (-1) f1, arr (dat "Nat") (dat "Nat")),
                  (TmName (-2) x1, dat "Nat")
                ]
            }
        )
      & flip
        runStateT
        ( SubtypeInferring.StcInferEnv
            { _tyVarCount = 0,
              _constraints = []
            }
        )
      & runExceptT

  (ty, env) <- case tyResult of
    Left err -> fail $ show err
    Right (ty', env) -> return (ty', env)

  return (ty, env)

testCase_infer :: Tm a -> Ty -> TestTree
testCase_infer pre_a ty = testCase ("infer " <> renderPretty pre_a <> " : " <> renderPretty ty) do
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
            let pre_a = app (var f1) (var x1)
            (ty, env) <- infer pre_a

            putStrLn $ "ty = " <> renderPretty ty
            putStrLn $ "constraints = " <> foldMap (("\n    • " <>) . renderPretty) env._constraints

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

var x = VarTm () (TmName () x)

lam x alpha b = LamTm () (TmName () x) alpha b

app f a = AppTm () f a

omega delta xi rho f x b = OmegaTm () delta xi rho f x b

let_ x alpha a b = LetTm () (TmName () x) alpha a b

coercion cc a = CoercionTm cc a

-- Coercion

cata xi delta = CataCoercion xi delta

roll delta = RollCoercion delta

unroll delta = UnrollCoercion delta

cov delta cc = CovariantCoercion delta cc
