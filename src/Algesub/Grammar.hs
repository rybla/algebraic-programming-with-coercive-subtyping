{- HLINT ignore "Use newtype instead of data" -}
{- HLINT ignore "Avoid lambda using `infix`" -}
{- HLINT ignore "Use <$>" -}
{- HLINT ignore "Functor law" -}

module Algesub.Grammar where

import Algesub.Pretty (Pretty (pretty))
import Control.Lens (Lens', view)
import Control.Monad.State (MonadState, get, modify)
import Data.String (IsString (fromString))
import Text.PrettyPrint (hsep, parens, (<+>))

class LensPos a pos | a -> pos where
  atPos :: Lens' a pos

getPos :: (LensPos a pos) => a -> pos
getPos = view atPos

data Ty
  = -- | functor application; D A
    FAppTy
      -- | delta; D
      TyName
      -- | alpha; A
      Ty
  | -- | arrow; A -> B
    ArrTy
      -- | alpha; A
      Ty
      -- | beta; B
      Ty
  | -- | algebra; D => X
    AlgTy
      -- | delta; D
      TyName
      -- | xi; X
      Ty
  | -- | datatype (datatypes do NOT have type parameters); D
    DatTy TyName
  | -- | omega type variable; X
    OmegaTy TyName
  | -- | type variable
    VarTy TyVar
  deriving (Show, Eq, Ord)

instance Pretty Ty where
  pretty (FAppTy delta alpha) = parens (pretty delta) <+> pretty alpha
  pretty (ArrTy alpha beta) = parens (pretty alpha <+> "->" <+> pretty beta)
  pretty (AlgTy delta xi) = parens (pretty delta <+> "=>" <+> pretty xi)
  pretty (DatTy delta) = pretty delta
  pretty (OmegaTy rho) = pretty rho
  pretty (VarTy x) = pretty x

data TyVar = TyVar Int
  deriving (Show, Eq, Ord)

instance Pretty TyVar where
  pretty (TyVar i) = "?" <> pretty i

data Tm pos
  = -- | variable; x
    VarTm pos TmName
  | -- | constructor; c(...)
    ConTm pos TyName [Tm pos]
  | -- | lambda; fun (x : A) -> b
    LamTm pos TmName Ty (Tm pos)
  | -- | application; (f) a
    AppTm pos (Tm pos) (Tm pos)
  | -- | algebra term; omega D X f x in b
    --
    -- Outside, `omega D X R f x in b : D => X`.
    -- Inside `b`, `f : R -> X` and `x : D R`
    -- Here `X` is the return type of `b`.
    OmegaTm
      pos
      -- | delta; D
      TyName
      -- | xi; X
      Ty
      -- | rho; R
      TyName
      -- | f
      TmName
      -- | x
      TmName
      -- | b
      (Tm pos)
  | -- | term definition; let x = a in b
    LetTm pos TmName Ty (Tm pos) (Tm pos)
  | -- coercion on a term; (c) a
    CoercionTm pos Coercion (Tm pos)
  deriving (Show, Eq, Ord)

deriving instance Functor Tm

instance Pretty (Tm pos) where
  pretty (VarTm _ x) = pretty x
  pretty (ConTm _ c args) = pretty c <> parens (hsep $ fmap (<> ",") $ fmap pretty args)
  pretty (LamTm _ x alpha b) = parens ("λ" <+> pretty x <+> ":" <+> pretty alpha <+> "." <+> pretty b)
  pretty (AppTm _ f a) = parens (pretty f) <+> pretty a
  pretty (OmegaTm _ delta xi rho f x b) = parens ("ω" <+> parens (pretty f <+> ":" <+> pretty (ArrTy (OmegaTy rho) xi)) <+> parens (pretty x <+> ":" <+> pretty (FAppTy delta (OmegaTy rho))) <+> "in" <+> pretty b)
  pretty (LetTm _ x alpha a b) = parens ("let" <+> pretty x <+> ":" <+> pretty alpha <+> "=" <+> pretty a <+> "in" <+> pretty b)
  pretty (CoercionTm _ cc a) = parens (pretty cc) <+> pretty a

instance LensPos (Tm pos) pos where
  atPos ff (VarTm p x) = (\p' -> VarTm p' x) <$> ff p
  atPos ff (ConTm p c args) = (\p' -> ConTm p' c args) <$> ff p
  atPos ff (LamTm p x alpha b) = (\p' -> LamTm p' x alpha b) <$> ff p
  atPos ff (AppTm p f a) = (\p' -> AppTm p' f a) <$> ff p
  atPos ff (OmegaTm p delta xi rho f x b) = (\p' -> OmegaTm p' delta xi rho f x b) <$> ff p
  atPos ff (LetTm p x a alpha b) = (\p' -> LetTm p' x a alpha b) <$> ff p
  atPos ff (CoercionTm p c a) = (\p' -> CoercionTm p' c a) <$> ff p

data Data pos = Data [DataVariant pos]
  deriving (Show, Eq, Ord)

instance Pretty (Data pos) where
  pretty (Data vs) = hsep $ fmap ("|" <+>) $ fmap pretty vs

data DataVariant pos = DataVariant TmName [Ty]
  deriving (Show, Eq, Ord)

instance Pretty (DataVariant pos) where
  pretty (DataVariant c params) = pretty c <> hsep (fmap (<> ",") $ fmap pretty params)

data Coercion
  = -- | catamorphism; (D => X) <: (D -> X)
    CataCoercion
      --- | xi; X
      Ty
      -- | delta; D
      TyName
  | -- | roll functor fixpoint; D D <: D
    RollCoercion
      -- | delta; D
      TyName
  | -- | unroll functor fixpoint; D <: D D
    UnrollCoercion
      -- | delta; D
      TyName
  | -- | map a coercion over a functor; cc:(A <: B) -> (D A <: D B)
    CovariantCoercion
      -- | delta; D
      TyName
      -- cc
      Coercion
  deriving (Show, Eq, Ord)

instance Pretty Coercion where
  pretty (CataCoercion xi delta) = "cata" <+> ("@" <> pretty xi) <+> ("@" <> pretty delta)
  pretty (RollCoercion delta) = "roll" <+> ("@" <> pretty delta)
  pretty (UnrollCoercion delta) = "unroll" <+> ("@" <> pretty delta)
  pretty (CovariantCoercion delta cc) = "cov" <+> ("@" <> pretty delta) <+> pretty cc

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

instance Pretty TyName where
  pretty (TyName x) = pretty x

instance IsString TyName where
  fromString = TyName

matchTyName :: TyName -> TyName -> Bool
matchTyName (TyName s1) (TyName s2) = s1 == s2

data TmName = TmName String
  deriving (Show, Eq, Ord)

instance IsString TmName where fromString = TmName

instance Pretty TmName where
  pretty (TmName x) = pretty x

-- | Subtypechecking constraint.
data Constraint pos
  = -- | A constraint of the form `alpha <: beta` that implies a coercion at the specified position.
    SubtypeConstraint pos Ty Ty
  deriving (Show, Eq, Ord)

instance Pretty (Constraint pos) where
  pretty (SubtypeConstraint _ alpha beta) = pretty alpha <+> "<:" <+> pretty beta

type IxConstraint pos = (Int, Constraint pos)

instance LensPos (Constraint pos) pos where
  atPos ff (SubtypeConstraint p alpha beta) = (\p' -> SubtypeConstraint p' alpha beta) <$> ff p

class AnnotateIntPos f where
  annotateIntPos :: (MonadState Int m) => f a -> m (f Int)

instance AnnotateIntPos Tm where
  annotateIntPos (VarTm _ x) = VarTm <$> nextIntPos <*> return x
  annotateIntPos (ConTm _ c args) = ConTm <$> nextIntPos <*> return c <*> (annotateIntPos `traverse` args)
  annotateIntPos (LamTm _ x alpha b) = LamTm <$> nextIntPos <*> return x <*> return alpha <*> annotateIntPos b
  annotateIntPos (AppTm _ f a) = AppTm <$> nextIntPos <*> annotateIntPos f <*> annotateIntPos a
  annotateIntPos (OmegaTm _ delta xi rho f x b) = OmegaTm <$> nextIntPos <*> return delta <*> return xi <*> return rho <*> return f <*> return x <*> annotateIntPos b
  annotateIntPos (LetTm _ x a alpha b) = LetTm <$> nextIntPos <*> return x <*> return a <*> annotateIntPos alpha <*> annotateIntPos b
  annotateIntPos (CoercionTm _ c a) = CoercionTm <$> nextIntPos <*> return c <*> annotateIntPos a

nextIntPos :: (MonadState Int m) => m Int
nextIntPos = do
  i <- get
  modify (1 +)
  return i
