module Algesub.Utility where

import Control.Monad (unless)
import Data.Function ((&))
import Data.Map (Map)
import Data.Map qualified as Map
import Text.PrettyPrint (Doc, brackets, hang, vcat, (<+>))
import Text.PrettyPrint.HughesPJClass (Pretty (pPrint))

unlessM :: (Monad m) => m Bool -> m () -> m ()
unlessM mb m = do
  b <- mb
  unless b m

pPrintMap :: (Pretty k, Pretty v) => Doc -> Map k v -> Doc
pPrintMap label m = m & Map.toList & fmap (\(k, v) -> (brackets (pPrint k) <> ":") <+> pPrint v) & vcat & hang label 4
