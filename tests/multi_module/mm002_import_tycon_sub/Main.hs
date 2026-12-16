-- Regression test for #823: an explicit constructor sublist `Shape(C1)`
-- must bring C1 into scope while leaving C2 out.
module Main where

import Lib (Shape(C1))

isC1 :: Shape -> Bool
isC1 C1 = True
isC1 _ = False

main :: IO ()
main = print (isC1 C1)
