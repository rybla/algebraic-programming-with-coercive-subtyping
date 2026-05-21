{- HLINT ignore "Eta reduce" -}
{-# OPTIONS_GHC -Wno-missing-signatures #-}

module Test.Algesub.Syntax.SimpleUnit where

import Algesub.Grammar

-- Ty

fapp f alpha = FAppTy f alpha

arr alpha beta = ArrTy alpha beta

alg delta xi = AlgTy delta xi

dat delta = DatTy delta

omegaTy rho = OmegaTy rho

varTy x = VarTy (TyVar x)

-- Tm

var x = VarTm () (TmName () x)

lam x alpha b = LamTm () (TmName () x) alpha b

app f a = AppTm () f a

omega delta xi rho f x b = OmegaTm () delta xi rho f x b

let_ x alpha a b = LetTm () (TmName () x) alpha a b

coercion cc a = CoercionTm cc a

-- Coercion

cata xi delta = CataCoercion xi delta

roll delta = RollCoercion delta

unroll delta = UnrollCoercion delta

cov delta cc = CovariantCoercion delta cc
