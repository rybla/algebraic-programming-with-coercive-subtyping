{- HLINT ignore "Eta reduce" -}
{-# OPTIONS_GHC -Wno-missing-signatures #-}

module Test.Algesub.Ex1 where

import Algesub.Grammar
import Algesub.Pretty (renderPretty)
import Algesub.SubtypeInferring (infer)
import Algesub.SubtypeInferring qualified as SubtypeInferring
import Control.Monad.Except (runExceptT)
import Control.Monad.Reader (ReaderT (runReaderT))
import Control.Monad.State (StateT (runStateT), evalStateT)
import Data.Function ((&))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))

spec :: TestTree
spec =
  testGroup
    "Ex1"
    [ testCase "ex1" do
        let pre_a = lam "x" (dat "Nat") (var "x")
        a <- pre_a & annotateIntPos & flip evalStateT 0
        a @?= a

        tyResult <-
          infer a
            & flip
              runReaderT
              ( SubtypeInferring.StcInferCtx
                  { _termScope = []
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

        ty <- case tyResult of
          Left err -> fail $ show err
          Right (ty, _) -> return ty

        putStrLn $ renderPretty ty

        return ()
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
