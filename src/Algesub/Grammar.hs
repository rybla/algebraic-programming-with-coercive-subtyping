{- HLINT ignore "Use newtype instead of data" -}

module Algesub.Grammar where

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
    OmegaVarTy (OmegaVar pos)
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
  | -- | datatype definition; let data A = ... in a
    DataTm pos TyName (Data pos) (Tm pos)
  | -- coercion on a term; (c) a
    CoercionTm (Coercion pos) (Tm pos)
  deriving (Show, Eq)

data Data pos = Data [DataVariant pos]
  deriving (Show, Eq)

data DataVariant pos = DataVariant (TmName pos) [Ty pos]
  deriving (Show, Eq)

data Coercion pos
  = -- | catamorphism; (D => X) <: (D -> X)
    CataCoercion
      pos
      --- | X
      (Ty pos)
      -- | D
      TyName
  | -- | roll functor fixpoint; F D <: D
    RollCoercion
      pos
      -- | F, D
      TyName
  | -- | unroll functor fixpoint; D <: F D
    UnrollCoercion
      pos
      -- | F, D
      TyName
  | -- | map a coercion over a functor; c:(A <: B) -> (F A <: F B)
    CovariantCoercion
      pos
      -- | F
      TyName
      -- c
      (Coercion pos)
  deriving (Show, Eq)

data TyName = TyName String
  deriving (Show, Eq, Ord)

data TmName pos = TmName pos String
  deriving (Show, Eq, Ord)

data OmegaVar pos = OmegaVar pos (TmName pos) (TmName pos)
  deriving (Show, Eq, Ord)
