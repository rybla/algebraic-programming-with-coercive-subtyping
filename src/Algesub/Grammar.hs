module Algesub.Grammar where

data Ty
  = -- | functor application
    FApp TyName Ty
  | -- | arrow
    Arr Ty Ty
  | -- | algebra
    Alg Ty
  | -- | datatype (datatypes do NOT have type parameters)
    Dat TyName

data Tm
  = -- | variable
    VarTm TmName
  | -- | lambda
    LamTm TmName Tm
  | -- | application
    AppTm Tm Tm
  | -- | algebra term
    OmegaTm TmName TmName Tm
  | -- | let local term definition
    LetTm TmName Ty Tm Tm
  | -- | local type definition
    LetTyTm TyName Ty Tm
  | -- | catamorphism
    CataTm Tm
  | -- | roll functor fixpoint
    RollTm Tm
  | -- | unroll functor fixpoint
    UnrollTm Tm

newtype TyName = TyName String

newtype TmName = TmName String
