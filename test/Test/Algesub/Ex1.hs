{- HLINT ignore "Eta reduce" -}
{- HLINT ignore "Use camelCase" -}
{- HLINT ignore "Redundant $" -}
{-# OPTIONS_GHC -Wno-missing-signatures #-}

module Test.Algesub.Ex1 (spec) where

import Algesub.Grammar
import Algesub.Pos
import Algesub.SubtypeInferring qualified as SubtypeInferring
import Algesub.SubtypeSolving qualified as SubtypeSolving
import Algesub.Typechecking qualified as Typechecking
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
import Text.PrettyPrint (Doc, hang, render, text, vcat, (<+>))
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
        "subtypeInfer"
        [ testCase_subtypeInfer
            "id"
            (lam "x" (dat nat) (var "x"))
            (arr (dat nat) (dat nat))
        ],
      testGroup
        "applySolution"
        [ testCase_applySolution
            "f1_x1"
            (app (var f1) (var x1))
            ( Map.fromList
                [ ([0], idData nat)
                ]
            )
            (CoercionTm [0, 0] (idData nat) (AppTm [0] (VarTm [1] f1) (VarTm [2] x1))),
          testCase_applySolution
            "f1_x1"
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
        "subtypeSolve"
        [ testCase_subtypeSolve
            "x1"
            (var x1)
            (dat nat)
            (Map.fromList [([0], idData nat)]),
          testCase_subtypeSolve
            "f1_x1"
            (app (var f1) (var x1))
            (dat nat)
            ( Map.fromList
                [ ([0], idData nat),
                  ([1], subArr (idData nat) (idData nat)),
                  ([2], idData nat)
                ]
            ),
          testCase_subtypeSolve
            "x2"
            (var x2)
            (dat nat)
            ( Map.fromList
                [ ([0], roll nat (idData nat))
                ]
            ),
          testCase_subtypeSolve
            "f1_x2"
            (app (var f1) (var x2))
            (dat nat)
            ( Map.fromList
                [ ([0], idData nat),
                  ([1], subArr (roll nat (idData nat)) (idData nat)),
                  ([2], cov nat (idData nat))
                ]
            ),
          testCase_subtypeSolve
            "x3"
            (var x3)
            (dat nat)
            ( Map.fromList
                [ ([0], roll nat (roll nat (idData nat)))
                ]
            ),
          testCase_subtypeSolve
            "f1_x3"
            (app (var f1) (var x3))
            (dat nat)
            ( Map.fromList
                [ ([0], idData nat),
                  ([1], subArr (roll nat (roll nat (idData nat))) (idData nat)),
                  ([2], cov nat (cov nat (idData nat)))
                ]
            ),
          testCase_subtypeSolve
            "zero"
            (con nat zero [])
            (dat nat)
            ( Map.fromList
                [ ([0], roll nat (idData nat))
                ]
            ),
          testCase_subtypeSolve
            "suc(zero)"
            (con nat suc [con nat zero []])
            (dat nat)
            ( Map.fromList
                [ ([0], roll nat (roll nat (idData nat))),
                  ([1], cov nat (idData nat))
                ]
            )
        ],
      testGroup "subtypeSolveAndTypeCheck" $
        [ testCase_subtypeSolveAndTypeCheck
            "x1"
            (var x1)
            (dat nat),
          testCase_subtypeSolveAndTypeCheck
            "f1_x1"
            (app (var f1) (var x1))
            (dat nat),
          testCase_subtypeSolveAndTypeCheck
            "x2"
            (var x2)
            (dat nat),
          testCase_subtypeSolveAndTypeCheck
            "f1_x2"
            (app (var f1) (var x2))
            (dat nat),
          testCase_subtypeSolveAndTypeCheck
            "x3"
            (var x3)
            (dat nat),
          testCase_subtypeSolveAndTypeCheck
            "f1_x3"
            (app (var f1) (var x3))
            (dat nat),
          testCase_subtypeSolveAndTypeCheck
            "zero"
            (con nat zero [])
            (dat nat),
          testCase_subtypeSolveAndTypeCheck
            "suc(zero)"
            (con nat suc [con nat zero []])
            (dat nat),
          testCase_subtypeSolveAndTypeCheck
            "true"
            (con bool true [])
            (dat bool),
          testCase_subtypeSolveAndTypeCheck
            "false"
            (con bool false [])
            (dat bool),
          testCase_subtypeSolveAndTypeCheck
            "omega01"
            (omega nat (dat bool) "R" "f" "x" (con bool true []))
            (dat nat)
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
      ),
      ( bool,
        Data
          [ DataVariant true [],
            DataVariant false []
          ]
      )
    ]

termScope =
  [ (f1, arr (dat nat) (dat nat)),
    (x1, dat nat),
    (x2, fapp nat (dat nat)),
    (x3, fapp nat (fapp nat (dat nat)))
  ]

initialStcInferCtx :: SubtypeInferring.StcInferCtx Pos
initialStcInferCtx =
  SubtypeInferring.StcInferCtx
    { _termScope = termScope,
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

subtypeInfer :: (Monad m) => Tm a -> T m (Ty, SubtypeInferring.StcInferEnv Pos)
subtypeInfer aPre = do
  a <- aPre & annotatePos & flip evalStateT [0]
  tyResult <-
    SubtypeInferring.infer a
      & flip runReaderT initialStcInferCtx
      & flip runStateT initialStcInferEnv
      & runExceptT

  (ty, env) <- case tyResult of
    Left err -> throwError . pPrint $ err
    Right (ty', env) -> return (ty', env)

  return (ty, env)

subtypeCheck :: (Monad m) => Tm pos -> Ty -> T m (Tm Pos, SubtypeInferring.StcInferEnv Pos)
subtypeCheck aPre ty = do
  a <- aPre & annotatePos & flip evalStateT initialPos
  tyResult <-
    SubtypeInferring.check ty a
      & flip runReaderT initialStcInferCtx
      & flip runStateT initialStcInferEnv
      & runExceptT

  (_, env) <- case tyResult of
    Left err -> throwError . pPrint $ err
    Right (ty', env) -> return (ty', env)

  return (a, env)

subtypeSolve :: (Monad m) => Tm pos -> Ty -> T m (Tm Pos, SubtypeInferring.StcInferEnv Pos, Solution Pos)
subtypeSolve aPre alpha = do
  (a, env) <- subtypeCheck aPre alpha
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

testCase_subtypeInfer :: String -> Tm a -> Ty -> TestTree
testCase_subtypeInfer name aPre alpha = testCase name do
  (alphaSolved, _env) <- subtypeInfer aPre & runT
  unless (alphaSolved == alpha) . assertFailure . render $
    hang "Inferred type does not match expected type" 4 . vcat $
      [ "Inferred type:" <+> pPrint alphaSolved,
        "Expected type:" <+> pPrint alpha
      ]

testCase_applySolution :: String -> Tm () -> Solution Pos -> Tm Pos -> TestTree
testCase_applySolution name aPre sol aSol = testCase name do
  a <- aPre & annotatePos & flip evalStateT [0]
  let aSolved = applySolution sol a
  aSolved @?= aSol

testCase_subtypeSolve :: String -> Tm a -> Ty -> Solution Pos -> TestTree
testCase_subtypeSolve name aPre alpha solExpected =
  withResource
    ( do
        (a, _, solActual) <- subtypeSolve aPre alpha & runT
        let aSolved = applySolution solActual a
            aSolvedPruned = removeIdCoercions aSolved
        return (a, solActual, aSolved, aSolvedPruned)
    )
    (const (return ()))
    \getResource ->
      testGroup
        name
        [ testCase "solution" do
            (_a, solActual, _aSolved, _aSolvedPruned) <- getResource
            unless (solActual == solExpected) . assertFailure . render $
              hang "Found solution doesn't match expected solution" 4 . vcat $
                [ pPrintMap "Found solution:" solActual,
                  pPrintMap "Expected solution:" solExpected
                ],
          goldenVsString "golden" ("golden/subtypeSolve/" <> name <> ".txt") do
            (a, _solActual, aSolved, aSolvedPruned) <- getResource
            return . BS.packChars $
              unlines
                [ "original                       : " <> prettyShow a,
                  "with explicit coercions        : " <> prettyShow aSolved,
                  "with pruned explicit coercions : " <> prettyShow aSolvedPruned
                ]
        ]

testCase_subtypeSolveAndTypeCheck :: String -> Tm a -> Ty -> TestTree
testCase_subtypeSolveAndTypeCheck name aPre alpha =
  withResource
    ( do
        (a, _, sol) <- subtypeSolve aPre alpha & runT
        let aSolved = applySolution sol a
            aSolvedPruned = removeIdCoercions aSolved
        return (a, sol, aSolved, aSolvedPruned)
    )
    (const (return ()))
    \getResource ->
      testGroup
        name
        [ testCase "solution" do
            (_a, _sol, _aSolved, aSolvedPruned) <- getResource
            result <-
              Typechecking.check alpha aSolvedPruned
                & flip
                  runReaderT
                  Typechecking.TcCtx
                    { _termScope = termScope,
                      _dataScope = dataScope
                    }
                & flip
                  evalStateT
                  Typechecking.TcEnv
                    { _sigma = Map.empty,
                      -- TODO: is this necessary? or should i count how many type vars are in `a` or something??
                      _tyVarCount = 1000
                    }
                & runExceptT
            case result of
              Left err ->
                assertFailure . render $
                  hang "Typechecking error:" 4 . vcat $
                    [ pPrint err,
                      text $ show err
                    ]
              Right () -> return (),
          goldenVsString "golden" ("golden/subtypeSolveAndTypeCheck/" <> name <> ".txt") do
            (a, _sol, aSolved, aSolvedPruned) <- getResource
            return . BS.packChars $
              unlines
                [ "original                       : " <> prettyShow a,
                  "with explicit coercions        : " <> prettyShow aSolved,
                  "with pruned explicit coercions : " <> prettyShow aSolvedPruned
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

true = "true" :: TmName

false = "false" :: TmName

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
