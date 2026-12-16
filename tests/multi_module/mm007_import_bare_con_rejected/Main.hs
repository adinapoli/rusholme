-- #823: a bare `C1` import item does not import the data constructor.
module Main where

import Lib (C1)

value = C1

main :: IO ()
main = putStrLn "unreachable"
