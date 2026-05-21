module Algesub.SubtypeSolving.Common where

import Algesub.Chronolog
import Algesub.Grammar qualified as G
import Chronolog.Grammar (pattern (:%))
import Chronolog.Grammar qualified as Cg
import Data.Function ((&))
import Data.List (stripPrefix)
import Data.Map (Map)
import Text.Read (readMaybe)

type Solution pos = Map pos G.Coercion

class IsoExpr a where
  toExpr :: a -> Expr
  fromExpr :: Expr -> Either (String, Expr) a

--------------------------------------------------------------------------------
-- Constraints (Atom)
--------------------------------------------------------------------------------

pattern Subtype :: Expr -> Expr -> Expr -> Atom
pattern Subtype cc alpha beta = Cg.Atom "Subtype" [cc, alpha, beta]

-- TODO: fill the undefined depending on if this is an assumption or requirement
toAtomFromConstraint :: (Show pos) => G.IxConstraint pos -> Atom
toAtomFromConstraint c@(_, G.SubtypeConstraint _ alpha beta) =
  Subtype (Cg.VarExpr (fromIxConstraintToVar c)) (toExpr alpha) (toExpr beta)

-- | There is a pure mapping from constraints to variables, which uses a
-- constraint's position to uniquely specify the variable.
fromIxConstraintToVar :: (Show pos) => G.IxConstraint pos -> Var
fromIxConstraintToVar (i, G.SubtypeConstraint pos _ _) = Cg.Var (V ("Constraint@" <> show pos)) (Just i)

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

pattern OmegaTy :: Expr -> Expr
pattern OmegaTy c = "OmegaTy" :% [c]

instance IsoExpr G.Ty where
  toExpr (G.FAppTy delta alpha) = FAppTy (toExpr delta) (toExpr alpha)
  toExpr (G.ArrTy alpha beta) = ArrTy (toExpr alpha) (toExpr beta)
  toExpr (G.AlgTy delta alpha) = AlgTy (toExpr delta) (toExpr alpha)
  toExpr (G.DatTy delta) = DatTy (toExpr delta)
  toExpr (G.OmegaTy o) = OmegaTy (toExpr o)
  toExpr (G.VarTy x) = toExpr x

  fromExpr (FAppTy delta alpha) = G.FAppTy <$> fromExpr delta <*> fromExpr alpha
  fromExpr (ArrTy alpha beta) = G.ArrTy <$> fromExpr alpha <*> fromExpr beta
  fromExpr (AlgTy delta alpha) = G.AlgTy <$> fromExpr delta <*> fromExpr alpha
  fromExpr (DatTy delta) = G.DatTy <$> fromExpr delta
  fromExpr (OmegaTy c) = G.OmegaTy <$> fromExpr c
  fromExpr e | Right x <- fromExpr e = return $ G.VarTy x
  fromExpr e = Left ("Ty", e)

instance IsoExpr G.TyName where
  toExpr (G.TyName s) = "TyName" :% [toExpr s]

  fromExpr ("TyName" :% [s]) = G.TyName <$> fromExpr s
  fromExpr e = Left ("TyName", e)

instance IsoExpr G.TyVar where
  toExpr (G.TyVar i) = Cg.VarExpr (Cg.Var (V $ "TyVar:" <> show i) (Just i))

  fromExpr (Cg.VarExpr x)
    | Just _ <- x.labelVar & (\(V s) -> s) & stripPrefix "TyVar:",
      Just i <- x.indexVar =
        Right (G.TyVar i)
  fromExpr e = Left ("TyVar", e)

isVarTy :: Expr -> Bool
isVarTy (Cg.VarExpr {}) = True
isVarTy _ = False

isOmegaTy :: Expr -> Bool
isOmegaTy (OmegaTy {}) = True
isOmegaTy _ = False

isDatTy :: Expr -> Bool
isDatTy (DatTy {}) = True
isDatTy _ = False

isFAppTy :: Expr -> Bool
isFAppTy (FAppTy {}) = True
isFAppTy _ = False

--------------------------------------------------------------------------------
-- Coercions (Expr)
--------------------------------------------------------------------------------

pattern CataCoercion :: Expr -> Expr -> Expr
pattern CataCoercion x delta = "CataCoercion" :% [x, delta]

pattern RollCoercion :: Expr -> Expr -> Expr
pattern RollCoercion delta cc = "RollCoercion" :% [delta, cc]

pattern UnrollCoercion :: Expr -> Expr -> Expr
pattern UnrollCoercion delta cc = "UnrollCoercion" :% [delta, cc]

pattern CovariantCoercion :: Expr -> Expr -> Expr
pattern CovariantCoercion delta c = "CovariantCoercion" :% [delta, c]

pattern IdDataCoercion :: Expr -> Expr
pattern IdDataCoercion delta = "IdDataCoercion" :% [delta]

pattern IdOmegaCoercion :: Expr -> Expr
pattern IdOmegaCoercion rho = "IdOmegaCoercion" :% [rho]

pattern SubArrCoercion :: Expr -> Expr -> Expr
pattern SubArrCoercion ccX ccY = "SubArrCoercion" :% [ccX, ccY]

instance IsoExpr G.Coercion where
  toExpr (G.CataCoercion delta xi) = CataCoercion (toExpr delta) (toExpr xi)
  toExpr (G.RollCoercion delta cc) = RollCoercion (toExpr delta) (toExpr cc)
  toExpr (G.UnrollCoercion delta cc) = UnrollCoercion (toExpr delta) (toExpr cc)
  toExpr (G.CovariantCoercion delta c) = CovariantCoercion (toExpr delta) (toExpr c)
  toExpr (G.IdDataCoercion delta) = IdDataCoercion (toExpr delta)
  toExpr (G.IdOmegaCoercion rho) = IdOmegaCoercion (toExpr rho)
  toExpr (G.SubArrCoercion ccX ccY) = SubArrCoercion (toExpr ccX) (toExpr ccY)

  fromExpr (CataCoercion delta xi) = G.CataCoercion <$> fromExpr delta <*> fromExpr xi
  fromExpr (RollCoercion delta cc) = G.RollCoercion <$> fromExpr delta <*> fromExpr cc
  fromExpr (UnrollCoercion delta cc) = G.UnrollCoercion <$> fromExpr delta <*> fromExpr cc
  fromExpr (CovariantCoercion delta c) = G.CovariantCoercion <$> fromExpr delta <*> fromExpr c
  fromExpr (IdDataCoercion delta) = G.IdDataCoercion <$> fromExpr delta
  fromExpr (IdOmegaCoercion rho) = G.IdOmegaCoercion <$> fromExpr rho
  fromExpr (SubArrCoercion ccX ccY) = G.SubArrCoercion <$> fromExpr ccX <*> fromExpr ccY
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
