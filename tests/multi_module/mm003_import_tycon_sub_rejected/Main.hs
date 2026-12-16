-- Negative regression test for #823: importing `Shape(C1)` must not make C2
-- visible; the renamer must reject the `C2` reference as not in scope.
module Main where

import Lib (Shape(C1))

bad :: Shape
bad = C2

main :: IO ()
main = print True
