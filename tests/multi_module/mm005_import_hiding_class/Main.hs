-- #823: hiding a bare class leaves its methods in scope.
module Main where

import Lib hiding (MyClass)

main :: IO ()
main = putStrLn (show (myMethod True))
