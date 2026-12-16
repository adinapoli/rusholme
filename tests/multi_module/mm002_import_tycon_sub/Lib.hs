-- Fixture for #823: `Shape(..)` exports both constructors so Main can
-- selectively import just C1.
module Lib (Shape(..)) where

data Shape = C1 | C2
