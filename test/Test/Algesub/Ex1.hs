{- HLINT ignore "Eta reduce" -}
{- HLINT ignore "Use camelCase" -}
{- HLINT ignore "Redundant $" -}
{-# OPTIONS_GHC -Wno-missing-signatures #-}

module Test.Algesub.Ex1 (spec) where

import Algesub.Grammar
import Algesub.Pos
import Algesub.SubtypeInferring qualified as SubtypeInferring
import Algesub.SubtypeSolving qualified as SubtypeSolving
import Algesub.Utility (pPrintMap)
import Chronolog.Engine (Gas (FiniteGas))
import Control.Monad (unless)
import Control.Monad.Except (ExceptT, MonadError (throwError), runExceptT, throwError)
import Control.Monad.Reader (ReaderT (runReaderT))
import Control.Monad.State (StateT (runStateT), evalStateT)
import Control.Monad.Writer (MonadWriter (tell), WriterT (runWriterT))
import Data.ByteString.Lazy.Internal qualified as BS
import Data.Function ((&))
import Data.Map qualified as Map
import Test.Tasty (TestTree, testGroup, withResource)
import Test.Tasty.Golden (goldenVsString)
import Test.Tasty.HUnit (assertFailure, testCase, (@?=))
import Text.PrettyPrint (Doc, hang, render, vcat, (<+>))
import Text.PrettyPrint.HughesPJClass (Pretty (pPrint), prettyShow)
import Utility (bullets)

--------------------------------------------------------------------------------
-- Tests
--------------------------------------------------------------------------------

spec :: TestTree
spec =
  testGroup
    "Ex1"
    [ testGroup
        "infer"
        [ testCase_infer
            (lam "x" (dat nat) (var "x"))
            (arr (dat nat) (dat nat))
        ],
      testGroup
        "applySolution"
        [ testCase_applySolution
            (app (var f1) (var x1))
            ( Map.fromList
                [ ([0], idData nat)
                ]
            )
            (CoercionTm [0, 0] (idData nat) (AppTm [0] (VarTm [1] f1) (VarTm [2] x1))),
          testCase_applySolution
            (app (var f1) (var x1))
            ( Map.fromList
                [ ([0], idData nat),
                  ([1], subArr (idData nat) (idData nat)),
                  ([2], idData nat)
                ]
            )
            ( CoercionTm
                [0, 0]
                (IdDataCoercion nat)
                ( AppTm
                    [0]
                    (CoercionTm [0, 1] (SubArrCoercion (IdDataCoercion nat) (IdDataCoercion nat)) (VarTm [1] f1))
                    (CoercionTm [0, 2] (IdDataCoercion nat) (VarTm [2] x1))
                )
            )
        ],
      testGroup
        "solve"
        [ testCase_checkAndSolve
            "x1"
            (var x1)
            (dat nat)
            (Map.fromList [([0], idData nat)]),
          testCase_checkAndSolve
            "f1_x1"
            (app (var f1) (var x1))
            (dat nat)
            ( Map.fromList
                [ ([0], idData nat),
                  ([1], subArr (idData nat) (idData nat)),
                  ([2], idData nat)
                ]
            ),
          testCase_checkAndSolve
            "x2"
            (var x2)
            (dat nat)
            ( Map.fromList
                [ ([0], roll nat (idData nat))
                ]
            ),
          testCase_checkAndSolve
            "f1_x2"
            (app (var f1) (var x2))
            (dat nat)
            ( Map.fromList
                [ ([0], idData nat),
                  ([1], subArr (roll nat (idData nat)) (idData nat)),
                  ([2], cov nat (idData nat))
                ]
            ),
          testCase_checkAndSolve
            "x3"
            (var x3)
            (dat nat)
            ( Map.fromList
                [ ([0], roll nat (roll nat (idData nat)))
                ]
            ),
          testCase_checkAndSolve
            "f1_x3"
            (app (var f1) (var x3))
            (dat nat)
            ( Map.fromList
                [ ([0], idData nat),
                  ([1], subArr (roll nat (roll nat (idData nat))) (idData nat)),
                  ([2], cov nat (cov nat (idData nat)))
                ]
            ),
          testCase_checkAndSolve
            "zero"
            (con nat zero [])
            (dat nat)
            ( Map.fromList
                [ ([0], roll nat (idData nat))
                ]
            ),
          testCase_checkAndSolve
            "suc(zero)"
            (con nat suc [con nat zero []])
            (dat nat)
            ( Map.fromList
                [ ([0], roll nat (roll nat (idData nat))),
                  ([1], cov nat (idData nat))
                ]
            )
        ]
    ]

--------------------------------------------------------------------------------
-- Definitions
--------------------------------------------------------------------------------

dataScope =
  Map.fromList
    [ ( nat,
        Data
          [ DataVariant zero [],
            DataVariant suc [DataParamTy]
          ]
      )
    ]

initialStcInferCtx :: SubtypeInferring.StcInferCtx Pos
initialStcInferCtx =
  SubtypeInferring.StcInferCtx
    { _termScope =
        [ (f1, arr (dat nat) (dat nat)),
          (x1, dat nat),
          (x2, fapp nat (dat nat)),
          (x3, fapp nat (fapp nat (dat nat)))
        ],
      _dataScope = dataScope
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
    { _dataScope = dataScope,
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
              hang "Error:" 4 err
            ]
    (Right a, _logs) -> return a

infer :: (Monad m) => Tm a -> T m (Ty, SubtypeInferring.StcInferEnv Pos)
infer pre_a = do
  a <- pre_a & annotatePos & flip evalStateT [0]
  tyResult <-
    SubtypeInferring.infer a
      & flip runReaderT initialStcInferCtx
      & flip runStateT initialStcInferEnv
      & runExceptT

  (ty, env) <- case tyResult of
    Left err -> throwError . pPrint $ err
    Right (ty', env) -> return (ty', env)

  return (ty, env)

check :: (Monad m) => Tm pos -> Ty -> T m (Tm Pos, SubtypeInferring.StcInferEnv Pos)
check pre_a ty = do
  a <- pre_a & annotatePos & flip evalStateT initialPos
  tyResult <-
    SubtypeInferring.check ty a
      & flip runReaderT initialStcInferCtx
      & flip runStateT initialStcInferEnv
      & runExceptT

  (_, env) <- case tyResult of
    Left err -> throwError . pPrint $ err
    Right (ty', env) -> return (ty', env)

  return (a, env)

checkAndSolve :: (Monad m) => Tm pos -> Ty -> T m (Tm Pos, SubtypeInferring.StcInferEnv Pos, Solution Pos)
checkAndSolve pre_a alpha = do
  (a, env) <- check pre_a alpha
  tell [hang "constraints:" 4 $ bullets (pPrint <$> env._constraints)]

  result <-
    SubtypeSolving.solve env._constraints
      & flip runReaderT initialStcSolveCtx
      & flip runStateT initialStcSolveEnv
      & runExceptT
      & runWriterT

  solution <- case result of
    (Left err, msgs) ->
      throwError $
        vcat
          [ "Failed to solve constraints:",
            hang "Messages" 4 $ vcat (pPrint <$> msgs),
            hang "Error:" 4 $ pPrint err
          ]
    (Right (solution, _env), _msgs) -> return solution

  tell [pPrintMap "solution" solution]

  return (a, env, solution)

testCase_infer :: Tm a -> Ty -> TestTree
testCase_infer pre_a alpha = testCase (render $ "infer" <+> pPrint pre_a <+> ":" <+> pPrint alpha) do
  (alpha', _env) <- infer pre_a & runT
  unless (alpha' == alpha) . assertFailure . render $
    hang "Inferred type does not match expected type" 4 . vcat $
      [ "Inferred type:" <+> pPrint alpha',
        "Expected type:" <+> pPrint alpha
      ]

testCase_applySolution :: Tm () -> Solution Pos -> Tm Pos -> TestTree
testCase_applySolution aPre sol aSol = testCase (render $ "applySolution to" <+> pPrint aPre) do
  a <- aPre & annotatePos & flip evalStateT [0]
  let a' = applySolution sol a
  a' @?= aSol

testCase_checkAndSolve :: String -> Tm a -> Ty -> Solution Pos -> TestTree
testCase_checkAndSolve name pre_a alpha sol =
  withResource
    ( do
        (a, _, sol') <- checkAndSolve pre_a alpha & runT
        let a' = applySolution sol' a
            a'' = removeIdCoercions a'
        return (a, sol', a', a'')
    )
    (const (return ()))
    \getResource ->
      testGroup
        name
        [ testCase "solution" do
            (_a, sol', _a', _a'') <- getResource
            unless (sol' == sol) . assertFailure . render $
              hang "Found solution doesn't match expected solution" 4 . vcat $
                [ pPrintMap "Found solution:" sol',
                  pPrintMap "Expected solution:" sol
                ],
          goldenVsString "golden" ("golden/" <> name <> ".txt") do
            (a, _sol', a', a'') <- getResource
            return . BS.packChars $
              unlines
                [ "original                       : " <> prettyShow a,
                  "with explicit coercions        : " <> prettyShow a',
                  "with pruned explicit coercions : " <> prettyShow a''
                ]
        ]

--------------------------------------------------------------------------------
-- Syntax
--------------------------------------------------------------------------------

-- Names

f1 = "f1" :: TmName

x1 = "x1" :: TmName

x2 = "x2" :: TmName

x3 = "x3" :: TmName

zero = "zero" :: TmName

suc = "suc" :: TmName

nat = "Nat" :: TyName

bool = "Bool" :: TyName

-- Ty

fapp = FAppTy

arr = ArrTy

alg = AlgTy

dat = DatTy

omegaTy = OmegaTy

varTy x = VarTy (TyVar x)

-- Tm

var = VarTm ()

lam = LamTm ()

app = AppTm ()

omega = OmegaTm ()

let_ = LetTm ()

coe = CoercionTm ()

con = ConTm ()

-- Coercion

cata = CataCoercion

roll = RollCoercion

unroll = UnrollCoercion

cov = CovCoercion

subArr = SubArrCoercion

idData = IdDataCoercion

idOmega = IdOmegaCoercion
