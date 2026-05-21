{- HLINT ignore "Use newtype instead of data" -}
{- HLINT ignore "Avoid lambda using `infix`" -}

module Algesub.Grammar where

import Control.Lens (Lens', view)
import Control.Monad.State (MonadState, get, modify)

class LensPos a pos | a -> pos where
  atPos :: Lens' a pos

getPos :: (LensPos a pos) => a -> pos
getPos = view atPos

data Ty
  = -- | functor application; F A
    FAppTy TyName Ty
  | -- | arrow; A -> B
    ArrTy Ty Ty
  | -- | algebra; A => B
    AlgTy TyName Ty
  | -- | datatype (datatypes do NOT have type parameters); D
    DatTy TyName
  | -- | omega type variable; X
    OmegaTy TyName
  | -- | type variable
    VarTy TyVar
  deriving (Show, Eq)

data TyVar = TyVar Int
  deriving (Show, Eq)

data Tm pos
  = -- | variable; x
    VarTm pos (TmName pos)
  | -- | lambda; fun (x : A) -> b
    LamTm pos (TmName pos) Ty (Tm pos)
  | -- | application; (f) a
    AppTm pos (Tm pos) (Tm pos)
  | -- | algebra term; omega D X f x in b
    --
    -- Outside, `omega R D X f x in b : D => X`.
    -- Inside `b`, `f : R -> X` and `x : F R`
    -- Here `X` is the return type of `b`.
    OmegaTm pos TyName TyName Ty (TmName pos) (TmName pos) (Tm pos)
  | -- | term definition; let x = a in b
    LetTm pos (TmName pos) Ty (Tm pos) (Tm pos)
  | -- coercion on a term; (c) a
    CoercionTm pos Coercion (Tm pos)
  deriving (Show, Eq)

instance LensPos (Tm pos) pos where
  atPos ff (VarTm p x) = (\p' -> VarTm p' x) <$> ff p
  atPos ff (LamTm p x alpha b) = (\p' -> LamTm p' x alpha b) <$> ff p
  atPos ff (AppTm p f a) = (\p' -> AppTm p' f a) <$> ff p
  atPos ff (OmegaTm p rho delta xi f x b) = (\p' -> OmegaTm p' rho delta xi f x b) <$> ff p
  atPos ff (LetTm p x a alpha b) = (\p' -> LetTm p' x a alpha b) <$> ff p
  atPos ff (CoercionTm p c a) = (\p' -> CoercionTm p' c a) <$> ff p

data DataDef pos = DataDef TyName (Data pos) (Tm pos)
  deriving (Show, Eq)

data Data pos = Data [DataVariant pos]
  deriving (Show, Eq)

data DataVariant pos = DataVariant (TmName pos) [Ty]
  deriving (Show, Eq)

data Coercion
  = -- | catamorphism; (D => X) <: (D -> X)
    CataCoercion
      --- | X
      Ty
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
      Coercion
  deriving (Show, Eq)

-- | From a coercion to its domain and codomain.
fromCoercionToArrow :: Coercion -> (Ty, Ty)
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

-- | Subtypechecking constraint.
data Constraint pos
  = -- | A constraint of the form `alpha <: beta` that implies a coercion at the specified position.
    SubtypeConstraint pos Ty Ty

type IxConstraint pos = (Int, Constraint pos)

instance LensPos (Constraint pos) pos where
  atPos ff (SubtypeConstraint p alpha beta) = (\p' -> SubtypeConstraint p' alpha beta) <$> ff p

class AnnotateIntPos f where
  annotateIntPos :: (MonadState Int m) => f a -> m (f Int)

instance AnnotateIntPos Tm where
  annotateIntPos (VarTm _ x) = VarTm <$> nextIntPos <*> annotateIntPos x
  annotateIntPos (LamTm _ x alpha b) = LamTm <$> nextIntPos <*> annotateIntPos x <*> return alpha <*> annotateIntPos b
  annotateIntPos (AppTm _ f a) = AppTm <$> nextIntPos <*> annotateIntPos f <*> annotateIntPos a
  annotateIntPos (OmegaTm _ rho delta xi f x b) = OmegaTm <$> nextIntPos <*> return rho <*> return delta <*> return xi <*> annotateIntPos f <*> annotateIntPos x <*> annotateIntPos b
  annotateIntPos (LetTm _ x a alpha b) = LetTm <$> nextIntPos <*> annotateIntPos x <*> return a <*> annotateIntPos alpha <*> annotateIntPos b
  annotateIntPos (CoercionTm _ c a) = CoercionTm <$> nextIntPos <*> return c <*> annotateIntPos a

instance AnnotateIntPos TmName where
  annotateIntPos (TmName _ x) = TmName <$> nextIntPos <*> return x

nextIntPos :: (MonadState Int m) => m Int
nextIntPos = do
  i <- get
  modify (1 +)
  return i
