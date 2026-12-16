-- Fixture for #823: `hiding (Shape)` hides only the type, not its constructors.
module Lib (Shape(..)) where

data Shape = C1 | C2
