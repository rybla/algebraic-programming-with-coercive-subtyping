module Algesub.SubtypeSolving.Common where

import Algesub.Chronolog
import Algesub.Grammar qualified as G
import Algesub.Utility (ToInt, toInt)
import Chronolog.Grammar (pattern (:%))
import Chronolog.Grammar qualified as Cg
import Data.Function ((&))
import Data.List (stripPrefix)
import Data.Map (Map)
import Text.Read (readMaybe)

type Solution pos = Map pos (G.Coercion pos)

class IsoExpr a where
  toExpr :: a -> Expr
  fromExpr :: Expr -> Either (String, Expr) a

--------------------------------------------------------------------------------
-- Constraints (Atom)
--------------------------------------------------------------------------------

pattern Subtype :: Expr -> Expr -> Expr -> Atom
pattern Subtype alpha beta cc = Cg.Atom "Subtype" [alpha, beta, cc]

-- TODO: fill the undefined depending on if this is an assumption or requirement
toAtomFromConstraint :: (IsoExpr pos, Show pos, ToInt pos) => G.Constraint pos -> Atom
toAtomFromConstraint c@(G.SubtypeConstraint _ alpha beta) =
  Subtype (toExpr alpha) (toExpr beta) (Cg.VarExpr (fromConstraintToVar c))

-- | There is a pure mapping from constraints to variables, which uses a
-- constraint's position to uniquely specify the variable.
fromConstraintToVar :: (Show pos, ToInt pos) => G.Constraint pos -> Var
fromConstraintToVar (G.SubtypeConstraint pos _ _) = Cg.Var (V (show pos)) (Just (toInt pos))

--------------------------------------------------------------------------------
-- Types (Expr)
--------------------------------------------------------------------------------

pattern FAppTy :: Expr -> Expr -> Expr
pattern FAppTy delta alpha = "FAppTy" :% [delta, alpha]

pattern ArrTy :: Expr -> Expr -> Expr
pattern ArrTy alpha beta = "ArrTy" :% [alpha, beta]

pattern AlgTy :: Expr -> Expr -> Expr
pattern AlgTy delta alpha = "AlgTy" :% [delta, alpha]

pattern DatTy :: Expr -> Expr
pattern DatTy delta = "DatTy" :% [delta]

pattern OmegaConstTy :: Expr -> Expr
pattern OmegaConstTy c = "OmegaConstTy" :% [c]

pattern VarTy :: Expr -> Expr
pattern VarTy x = "VarTy" :% [x]

instance (IsoExpr pos) => IsoExpr (G.Ty pos) where
  toExpr (G.FAppTy delta alpha) = FAppTy (toExpr delta) (toExpr alpha)
  toExpr (G.ArrTy alpha beta) = ArrTy (toExpr alpha) (toExpr beta)
  toExpr (G.AlgTy delta alpha) = AlgTy (toExpr delta) (toExpr alpha)
  toExpr (G.DatTy delta) = DatTy (toExpr delta)
  toExpr (G.OmegaConstTy c) = OmegaConstTy (toExpr c)
  toExpr (G.VarTy x) = VarTy (toExpr x)

  fromExpr (FAppTy delta alpha) = G.FAppTy <$> fromExpr delta <*> fromExpr alpha
  fromExpr (ArrTy alpha beta) = G.ArrTy <$> fromExpr alpha <*> fromExpr beta
  fromExpr (AlgTy delta alpha) = G.AlgTy <$> fromExpr delta <*> fromExpr alpha
  fromExpr (DatTy delta) = G.DatTy <$> fromExpr delta
  fromExpr (OmegaConstTy c) = G.OmegaConstTy <$> fromExpr c
  fromExpr (VarTy x) = G.VarTy <$> fromExpr x
  fromExpr e = Left ("Ty", e)

instance (IsoExpr pos) => IsoExpr (G.OmegaConst pos) where
  toExpr (G.OmegaConst p) = "OmegaConst" :% [toExpr p]

  fromExpr ("OmegaConst" :% [p]) = G.OmegaConst <$> fromExpr p
  fromExpr e = Left ("OmegaConst", e)

instance IsoExpr G.TyName where
  toExpr (G.TyName s) = "TyName" :% [toExpr s]

  fromExpr ("TyName" :% [s]) = G.TyName <$> fromExpr s
  fromExpr e = Left ("TyName", e)

instance IsoExpr G.TyVar where
  toExpr (G.TyVar i) = "TyVar" :% [toExpr i]

  fromExpr ("TyVar" :% [i]) = G.TyVar <$> fromExpr i
  fromExpr e = Left ("TyVar", e)

--------------------------------------------------------------------------------
-- Coercions (Expr)
--------------------------------------------------------------------------------

pattern CataCoercion :: Expr -> Expr -> Expr
pattern CataCoercion x delta = "CataCoercion" :% [x, delta]

pattern RollCoercion :: Expr -> Expr
pattern RollCoercion delta = "RollCoercion" :% [delta]

pattern UnrollCoercion :: Expr -> Expr
pattern UnrollCoercion delta = "UnrollCoercion" :% [delta]

pattern CovariantCoercion :: Expr -> Expr -> Expr
pattern CovariantCoercion delta c = "CovariantCoercion" :% [delta, c]

instance (IsoExpr pos) => IsoExpr (G.Coercion pos) where
  toExpr (G.CataCoercion x delta) = CataCoercion (toExpr x) (toExpr delta)
  toExpr (G.RollCoercion delta) = RollCoercion (toExpr delta)
  toExpr (G.UnrollCoercion delta) = UnrollCoercion (toExpr delta)
  toExpr (G.CovariantCoercion delta c) = CovariantCoercion (toExpr delta) (toExpr c)

  fromExpr (CataCoercion x delta) = G.CataCoercion <$> fromExpr x <*> fromExpr delta
  fromExpr (RollCoercion delta) = G.RollCoercion <$> fromExpr delta
  fromExpr (UnrollCoercion delta) = G.UnrollCoercion <$> fromExpr delta
  fromExpr (CovariantCoercion delta c) = G.CovariantCoercion <$> fromExpr delta <*> fromExpr c
  fromExpr e = Left ("Coercion", e)

--------------------------------------------------------------------------------
-- Literals (Expr)
--------------------------------------------------------------------------------

instance IsoExpr String where
  toExpr s = ("String:" ++ s) :% []

  fromExpr (s :% []) | Just s' <- s & stripPrefix "String:" = Right s'
  fromExpr e = Left ("String", e)

instance IsoExpr Int where
  toExpr i = show i :% []

  fromExpr (i :% []) | Just i' <- i & readMaybe @Int = Right i'
  fromExpr e = Left ("Int", e)
