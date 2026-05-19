module Algesub.Grammar where

data Ty pos
  = -- | functor application
    FAppTy pos (TyName pos) (Ty pos)
  | -- | arrow
    ArrTy pos (Ty pos) (Ty pos)
  | -- | algebra
    AlgTy pos (Ty pos)
  | -- | datatype (datatypes do NOT have type parameters)
    DatTy pos (TyName pos)

data Tm pos
  = -- | variable
    VarTm pos (TmName pos)
  | -- | lambda
    LamTm pos (TmName pos) (Tm pos)
  | -- | application
    AppTm pos (Tm pos) (Tm pos)
  | -- | algebra term
    OmegaTm pos (TmName pos) (TmName pos) (Tm pos)
  | -- | let local term definition
    LetTm pos (TmName pos) (Ty pos) (Tm pos) (Tm pos)
  | -- | local type definition
    LetTypeTm pos (TyName pos) (Ty pos) (Tm pos)
  | -- coercion on a term
    CoercionTm pos (Coercion pos) (Tm pos)

data Coercion pos
  = -- | catamorphism; Alg X -> (D -> X)
    CataCoercion
      pos
      --- | X
      (Ty pos)
      -- | D
      (TyName pos)
  | -- | roll functor fixpoint; F D -> D
    RollCoercion
      pos
      -- | F
      (TyName pos)
      -- | D
      (TyName pos)
  | -- | unroll functor fixpoint; D -> F D
    UnrollCoercion
      pos
      -- | D
      (TyName pos)
      -- | F
      (TyName pos)

data TyName pos = TyName pos String

data TmName pos = TmName pos String
