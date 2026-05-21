{- HLINT ignore "Use newtype instead of data" -}

module Algesub.Grammar where

class GetPos a pos | a -> pos where
  getPos :: a -> pos

data Ty pos
  = -- | functor application; F A
    FAppTy TyName (Ty pos)
  | -- | arrow; A -> B
    ArrTy (Ty pos) (Ty pos)
  | -- | algebra; A => B
    AlgTy TyName (Ty pos)
  | -- | datatype (datatypes do NOT have type parameters); D
    DatTy TyName
  | -- | omega type variable; X
    OmegaConstTy (OmegaConst pos)
  | -- | type variable
    VarTy TyVar
  deriving (Show, Eq)

data TyVar = TyVar Int
  deriving (Show, Eq)

data Tm pos
  = -- | variable; x
    VarTm pos (TmName pos)
  | -- | lambda; fun (x : A) -> b
    LamTm pos (TmName pos) (Ty pos) (Tm pos)
  | -- | application; (f) a
    AppTm pos (Tm pos) (Tm pos)
  | -- | algebra term; omega D X f x in b
    --
    -- Outside, `omega D X f x in b : D => X`.
    -- Inside `b`, `f : R -> X` and `x : F R`, where `R` is a fresh type constant bound here
    -- Here `X` is the return type of `b`.
    OmegaTm pos TyName (Ty pos) (TmName pos) (TmName pos) (Tm pos)
  | -- | term definition; let x = a in b
    LetTm pos (TmName pos) (Ty pos) (Tm pos) (Tm pos)
  | -- coercion on a term; (c) a
    CoercionTm pos (Coercion pos) (Tm pos)
  deriving (Show, Eq)

instance GetPos (Tm pos) pos where
  getPos (VarTm p _) = p
  getPos (LamTm p _ _ _) = p
  getPos (AppTm p _ _) = p
  getPos (OmegaTm p _ _ _ _ _) = p
  getPos (LetTm p _ _ _ _) = p
  getPos (CoercionTm p _ _) = p

data DataDef pos = DataDef TyName (Data pos) (Tm pos)
  deriving (Show, Eq)

data Data pos = Data [DataVariant pos]
  deriving (Show, Eq)

data DataVariant pos = DataVariant (TmName pos) [Ty pos]
  deriving (Show, Eq)

data Coercion pos
  = -- | catamorphism; (D => X) <: (D -> X)
    CataCoercion
      --- | X
      (Ty pos)
      -- | D
      TyName
  | -- | roll functor fixpoint; F D <: D
    RollCoercion
      -- | F, D
      TyName
  | -- | unroll functor fixpoint; D <: F D
    UnrollCoercion
      -- | F, D
      TyName
  | -- | map a coercion over a functor; c:(A <: B) -> (F A <: F B)
    CovariantCoercion
      -- | F
      TyName
      -- c
      (Coercion pos)
  deriving (Show, Eq)

-- | From a coercion to its domain and codomain.
fromCoercionToArrow :: Coercion pos -> (Ty pos, Ty pos)
fromCoercionToArrow (CataCoercion xi delta) = (AlgTy delta xi, ArrTy (DatTy delta) xi)
fromCoercionToArrow (RollCoercion delta) = (FAppTy delta (DatTy delta), DatTy delta)
fromCoercionToArrow (UnrollCoercion delta) = (DatTy delta, FAppTy delta (DatTy delta))
fromCoercionToArrow (CovariantCoercion delta c) =
  let (alpha, beta) = fromCoercionToArrow c
   in (FAppTy delta alpha, FAppTy delta beta)

data TyName = TyName String
  deriving (Show, Eq, Ord)

matchTyName :: TyName -> TyName -> Bool
matchTyName (TyName s1) (TyName s2) = s1 == s2

data TmName pos = TmName pos String
  deriving (Show, Eq, Ord)

matchTmName :: TmName pos -> TmName pos -> Bool
matchTmName (TmName _ s1) (TmName _ s2) = s1 == s2

data OmegaConst pos = OmegaConst pos
  deriving (Show, Eq, Ord)

-- | Subtypechecking constraint.
data Constraint pos
  = -- | A constraint of the form `alpha <: beta` that implies a coercion at the specified position.
    SubtypeConstraint pos (Ty pos) (Ty pos)

type IxConstraint pos = (Int, Constraint pos)

instance GetPos (Constraint pos) pos where
  getPos (SubtypeConstraint pos _ _) = pos
