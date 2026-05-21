import Test.Algesub.Ex1 qualified
import Test.Tasty (TestTree, defaultMain, testGroup)

main :: IO ()
main = defaultMain spec

spec :: TestTree
spec =
  testGroup
    "Spec"
    [ Test.Algesub.Ex1.spec
    ]
