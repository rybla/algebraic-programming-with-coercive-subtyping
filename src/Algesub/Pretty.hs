module Algesub.Pretty where

import Text.PrettyPrint (Doc, render, text)

class Pretty a where
  pretty :: a -> Doc

instance Pretty Int where pretty = text . show

instance Pretty String where pretty = text

renderPretty :: (Pretty a) => a -> String
renderPretty = render . pretty
