-- Fixture for #823: Main imports only C1, so using C2 must be rejected.
module Lib (Shape(..)) where

data Shape = C1 | C2
