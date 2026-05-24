{- HLINT ignore "Use newtype instead of data" -}
{- HLINT ignore "Avoid lambda using `infix`" -}
{- HLINT ignore "Use <$>" -}
{- HLINT ignore "Functor law" -}

module Algesub.Grammar where

import Algesub.Utility (joinWith)
import Control.Lens (Lens', view)
import Data.Function ((&))
import Data.Functor ((<&>))
import Data.Map (Map)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.String (IsString (fromString))
import Text.PrettyPrint (hsep, parens, text, (<+>))
import Text.PrettyPrint.HughesPJClass (Pretty (pPrint))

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
  | -- | datatype (datatypes do *not* have type parameters); D
    DatTy TyName
  | -- | omega type variable; X
    OmegaTy TyName
  | -- | type variable
    VarTy TyVar
  | -- | type parameter of datatype signature functor, which should *only* ever appear in `DataVariant`
    DataParamTy
  deriving (Show, Eq, Ord)

instance Pretty Ty where
  pPrint (FAppTy delta alpha) = parens (pPrint delta) <+> pPrint alpha
  pPrint (ArrTy alpha beta) = parens (pPrint alpha <+> "->" <+> pPrint beta)
  pPrint (AlgTy delta xi) = parens (pPrint delta <+> "=>" <+> pPrint xi)
  pPrint (DatTy delta) = pPrint delta
  pPrint (OmegaTy rho) = pPrint rho
  pPrint (VarTy x) = pPrint x
  pPrint DataParamTy = "#Self"

data TyVar = TyVar Int
  deriving (Show, Eq, Ord)

instance Pretty TyVar where
  pPrint (TyVar i) = "?" <> pPrint i

collectTyVars :: Ty -> Set TyVar
collectTyVars (FAppTy _ alpha) = alpha & collectTyVars
collectTyVars (ArrTy alpha beta) = Set.unions [alpha & collectTyVars, beta & collectTyVars]
collectTyVars (AlgTy _ xi) = xi & collectTyVars
collectTyVars (DatTy _) = Set.empty
collectTyVars (OmegaTy _) = Set.empty
collectTyVars (VarTy x) = Set.singleton x
collectTyVars DataParamTy = Set.empty

substituteDataParamTy :: TyVar -> Ty -> Ty
substituteDataParamTy x (FAppTy delta alpha) = FAppTy delta (alpha & substituteDataParamTy x)
substituteDataParamTy x (ArrTy alpha beta) = ArrTy (alpha & substituteDataParamTy x) (beta & substituteDataParamTy x)
substituteDataParamTy x (AlgTy delta xi) = AlgTy delta (xi & substituteDataParamTy x)
substituteDataParamTy _ (DatTy delta) = DatTy delta
substituteDataParamTy _ (OmegaTy rho) = OmegaTy rho
substituteDataParamTy _ (VarTy x) = VarTy x
substituteDataParamTy x DataParamTy = VarTy x

-- TODO: pattern-matching term
data Tm pos
  = -- | variable; x
    VarTm pos TmName
  | -- | constructor; delta.c(...)
    ConTm pos TyName TmName [Tm pos]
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
  pPrint (VarTm _ x) = pPrint x
  pPrint (ConTm _ delta c args) = (pPrint delta <> "." <> pPrint c) <> parens (hsep $ fmap (<> ",") $ fmap pPrint args)
  pPrint (LamTm _ x alpha b) = parens ("λ" <+> pPrint x <+> ":" <+> pPrint alpha <+> "." <+> pPrint b)
  pPrint (AppTm _ f a) = parens $ pPrint f <+> pPrint a
  pPrint (OmegaTm _ delta xi rho f x b) = parens ("ω" <+> parens (pPrint f <+> ":" <+> pPrint (ArrTy (OmegaTy rho) xi)) <+> parens (pPrint x <+> ":" <+> pPrint (FAppTy delta (OmegaTy rho))) <+> "in" <+> pPrint b)
  pPrint (LetTm _ x alpha a b) = parens ("let" <+> pPrint x <+> ":" <+> pPrint alpha <+> "=" <+> pPrint a <+> "in" <+> pPrint b)
  pPrint (CoercionTm _ cc a) = pPrint cc <+> pPrint a

instance LensPos (Tm pos) pos where
  atPos ff (VarTm p x) = (\p' -> VarTm p' x) <$> ff p
  atPos ff (ConTm p delta c args) = (\p' -> ConTm p' delta c args) <$> ff p
  atPos ff (LamTm p x alpha b) = (\p' -> LamTm p' x alpha b) <$> ff p
  atPos ff (AppTm p f a) = (\p' -> AppTm p' f a) <$> ff p
  atPos ff (OmegaTm p delta xi rho f x b) = (\p' -> OmegaTm p' delta xi rho f x b) <$> ff p
  atPos ff (LetTm p x a alpha b) = (\p' -> LetTm p' x a alpha b) <$> ff p
  atPos ff (CoercionTm p c a) = (\p' -> CoercionTm p' c a) <$> ff p

-- TODO: probably want to define a specific type for this recursive argument
-- rather than re-using the generic type variable structure, since I don't
-- really handle type variables in general yet.
--

-- | Defines signature functor for a datatype.
data Data = Data [DataVariant]
  deriving (Show, Eq, Ord)

instance Pretty Data where
  pPrint (Data vs) = "mu" <+> pPrint DataParamTy <+> "." <+> joinWith " | " (fmap pPrint vs)

data DataVariant = DataVariant TmName [Ty]
  deriving (Show, Eq, Ord)

instance Pretty DataVariant where
  pPrint (DataVariant c params) = pPrint c <+> joinWith " , " (fmap pPrint params)

data Coercion
  = -- | catamorphism; (D => X) <: (D -> X)
    CataCoercion
      -- | delta; D
      TyName
      --- | xi; X
      Ty
  | -- | roll functor fixpoint; X <: D |- D X <: D
    RollCoercion
      -- | delta; D
      TyName
      -- | X <: D
      Coercion
  | -- | unroll functor fixpoint; X <: D |- D <: D X
    UnrollCoercion
      -- | delta; D
      TyName
      -- | X <: D
      Coercion
  | -- | map a coercion over a functor; X <: Y |- D X <: D Y
    CovCoercion
      -- | delta; D
      TyName
      -- X <: Y
      Coercion
  | -- | identity for datatype; D <: D
    IdDataCoercion
      -- | delta; D
      TyName
  | -- | identity for omega type; R <: R
    IdOmegaCoercion
      -- | rho; R
      TyName
  | -- | X' <: X, Y <: Y' |- (X -> Y) <: (X' -> Y')
    SubArrCoercion
      Coercion
      Coercion
  -- TODO: add rule for SubAlgCoercion
  deriving (Show, Eq, Ord)

instance Pretty Coercion where
  pPrint (CataCoercion delta xi) = parens $ "cata" <+> ("@" <> pPrint delta) <+> ("@" <> pPrint xi)
  pPrint (RollCoercion delta cc) = parens $ "roll" <+> ("@" <> pPrint delta) <+> pPrint cc
  pPrint (UnrollCoercion delta cc) = parens $ "unroll" <+> ("@" <> pPrint delta) <+> pPrint cc
  pPrint (CovCoercion delta cc) = parens $ "cov" <+> ("@" <> pPrint delta) <+> pPrint cc
  pPrint (IdDataCoercion delta) = parens $ "idData" <+> ("@" <> pPrint delta)
  pPrint (IdOmegaCoercion rho) = parens $ "idOmega" <+> ("@" <> pPrint rho)
  pPrint (SubArrCoercion ccX ccY) = parens $ "subArr" <+> pPrint ccX <+> pPrint ccY

isIdCoercion :: Coercion -> Bool
isIdCoercion (IdDataCoercion _) = True
isIdCoercion (IdOmegaCoercion _) = True
isIdCoercion (SubArrCoercion ccX ccY) = isIdCoercion ccX && isIdCoercion ccY
isIdCoercion _ = False

-- TODO: handle other identities as well, such as cov id id
removeIdCoercions :: Tm pos -> Tm pos
removeIdCoercions (VarTm pos x) = VarTm pos x
removeIdCoercions (ConTm pos delta c args) = ConTm pos delta c (args <&> removeIdCoercions)
removeIdCoercions (LamTm pos x alpha b) = LamTm pos x alpha (b & removeIdCoercions)
removeIdCoercions (AppTm pos f a) = AppTm pos (f & removeIdCoercions) (a & removeIdCoercions)
removeIdCoercions (OmegaTm pos delta xi rho f x b) = OmegaTm pos delta xi rho f x (b & removeIdCoercions)
removeIdCoercions (LetTm pos x alpha a b) = LetTm pos x alpha (a & removeIdCoercions) (b & removeIdCoercions)
removeIdCoercions (CoercionTm pos cc a) = (if isIdCoercion cc then id else CoercionTm pos cc) (a & removeIdCoercions)

-- | From a coercion to its domain and codomain.
fromCoercionToArrow :: Coercion -> (Ty, Ty)
fromCoercionToArrow (CataCoercion delta xi) = (AlgTy delta xi, ArrTy (DatTy delta) xi)
fromCoercionToArrow (RollCoercion delta cc) = (FAppTy delta xi, DatTy delta)
  where
    (xi, _) = fromCoercionToArrow cc
fromCoercionToArrow (UnrollCoercion delta cc) = (DatTy delta, FAppTy delta xi)
  where
    (xi, _) = fromCoercionToArrow cc
fromCoercionToArrow (CovCoercion delta c) = (FAppTy delta xi, FAppTy delta yi)
  where
    (xi, yi) = fromCoercionToArrow c
fromCoercionToArrow (IdDataCoercion delta) = (DatTy delta, DatTy delta)
fromCoercionToArrow (IdOmegaCoercion delta) = (OmegaTy delta, OmegaTy delta)
fromCoercionToArrow (SubArrCoercion ccX ccY) = (ArrTy xi yi', ArrTy xi' yi)
  where
    (xi', yi) = fromCoercionToArrow ccX
    (xi, yi') = fromCoercionToArrow ccY

data TyName = TyName String
  deriving (Show, Eq, Ord)

instance Pretty TyName where
  pPrint (TyName x) = text x

instance IsString TyName where
  fromString = TyName

data TmName = TmName String
  deriving (Show, Eq, Ord)

instance IsString TmName where fromString = TmName

instance Pretty TmName where
  pPrint (TmName x) = text x

-- | Subtypechecking constraint.
data Constraint pos
  = -- | A constraint of the form `alpha <: beta` that implies a coercion at the specified position.
    SubtypeConstraint pos Ty Ty
  deriving (Show, Eq, Ord)

instance Pretty (Constraint pos) where
  pPrint (SubtypeConstraint _ alpha beta) = pPrint alpha <+> "<:" <+> pPrint beta

type IxConstraint pos = (Int, Constraint pos)

instance LensPos (Constraint pos) pos where
  atPos ff (SubtypeConstraint p alpha beta) = (\p' -> SubtypeConstraint p' alpha beta) <$> ff p

type Solution pos = Map pos Coercion
