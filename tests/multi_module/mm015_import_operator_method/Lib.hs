-- Fixture for #823: class-operator method selected via `MyClass((+++))`.
module Lib (MyClass(..)) where

class MyClass a where
  (+++) :: a -> a -> a

instance MyClass Bool where
  x +++ y = x && y
