module Algesub.Pos where

import Algesub.Grammar
import Control.Monad.State (MonadState, get, modify)
import Data.Function ((&))
import Data.Functor ((<&>))
import Data.Map qualified as Map

class (Ord a) => OrdXXX a where
  -- succ in dim 1
  next1OrdXXX :: a -> a

  -- succ in dim2
  next2OrdXXX :: a -> a

instance OrdXXX [Int] where
  next1OrdXXX [] = error "The `[Int]` must have at least one element in order for `next1OrdXXX` to be distinct from `next2OrdXXX`"
  next1OrdXXX (x : xs) = x + 1 : xs

  next2OrdXXX xs = 0 : xs

type Pos = [Int]

initialPos :: Pos
initialPos = [0]

class AnnotatePos f where
  annotatePos :: (MonadState Pos m) => f a -> m (f Pos)

instance AnnotatePos Tm where
  annotatePos (VarTm _ x) = VarTm <$> nextPos <*> return x
  annotatePos (ConTm _ delta c args) = ConTm <$> nextPos <*> return delta <*> return c <*> (annotatePos `traverse` args)
  annotatePos (LamTm _ x alpha b) = LamTm <$> nextPos <*> return x <*> return alpha <*> annotatePos b
  annotatePos (AppTm _ f a) = AppTm <$> nextPos <*> annotatePos f <*> annotatePos a
  annotatePos (OmegaTm _ delta xi rho f x b) = OmegaTm <$> nextPos <*> return delta <*> return xi <*> return rho <*> return f <*> return x <*> annotatePos b
  annotatePos (LetTm _ x a alpha b) = LetTm <$> nextPos <*> return x <*> return a <*> annotatePos alpha <*> annotatePos b
  annotatePos (CoercionTm _ c a) = CoercionTm <$> nextPos <*> return c <*> annotatePos a

nextPos :: (MonadState Pos m) => m Pos
nextPos = do
  i <- get
  modify next1OrdXXX
  return i

applyCoercionAt :: (OrdXXX pos) => Tm pos -> pos -> Coercion -> Tm pos
applyCoercionAt tm pos cc = CoercionTm (next2OrdXXX pos) cc tm

applySolution :: (OrdXXX pos) => Solution pos -> Tm pos -> Tm pos
applySolution sol (VarTm pos x) = sol & Map.lookup pos & maybe tm (applyCoercionAt tm pos)
  where
    tm = VarTm pos x
applySolution sol (ConTm pos delta c args) = sol & Map.lookup pos & maybe tm (applyCoercionAt tm pos)
  where
    tm = ConTm pos delta c (args <&> applySolution sol)
applySolution sol (LamTm pos x alpha b) = sol & Map.lookup pos & maybe tm (applyCoercionAt tm pos)
  where
    tm = LamTm pos x alpha (b & applySolution sol)
applySolution sol (AppTm pos f a) = sol & Map.lookup pos & maybe tm (applyCoercionAt tm pos)
  where
    tm = AppTm pos (f & applySolution sol) (a & applySolution sol)
applySolution sol (OmegaTm pos delta xi rho f x b) = sol & Map.lookup pos & maybe tm (applyCoercionAt tm pos)
  where
    tm = OmegaTm pos delta xi rho f x (b & applySolution sol)
applySolution sol (LetTm pos x alpha a b) = sol & Map.lookup pos & maybe tm (applyCoercionAt tm pos)
  where
    tm = LetTm pos x alpha (a & applySolution sol) (b & applySolution sol)
applySolution sol (CoercionTm pos c a) = sol & Map.lookup pos & maybe tm (applyCoercionAt tm pos)
  where
    tm = CoercionTm pos c (a & applySolution sol)
