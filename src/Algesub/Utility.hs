module Algesub.Utility where

import Control.Monad (unless)

unlessM :: (Monad m) => m Bool -> m () -> m ()
unlessM mb m = do
  b <- mb
  unless b m

class ToInt a where
  toInt :: a -> Int