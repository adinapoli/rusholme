-- Fixture for #823: `data T = T | U` shares a type and constructor name.
module Lib (T(..)) where

data T = T | U
