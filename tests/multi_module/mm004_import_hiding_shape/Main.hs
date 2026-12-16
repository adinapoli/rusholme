-- #823: hiding a bare type leaves its constructors in scope.
module Main where

import Lib hiding (Shape)

value = C1

main :: IO ()
main = putStrLn "C1 ok"
