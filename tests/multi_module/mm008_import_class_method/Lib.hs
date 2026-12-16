-- Fixture for #823: class-method selected via `MyClass(myMethod)`.
module Lib (MyClass(..)) where

class MyClass a where
  myMethod :: a -> Bool

instance MyClass Bool where
  myMethod True = True
  myMethod False = False
