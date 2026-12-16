-- Fixture for #823: a bare data-constructor import item is not valid.
module Lib (Shape(..)) where

data Shape = C1 | C2
