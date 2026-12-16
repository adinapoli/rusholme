-- Fixture for #823: `hiding (MyClass)` hides only the class, not its methods.
module Lib (MyClass(..)) where

class MyClass a where
  myMethod :: a -> Bool

instance MyClass Bool where
  myMethod True = True
  myMethod False = False
