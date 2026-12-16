-- #823: parenthesised operator methods in an import sublist.
module Main where

import Lib (MyClass((+++)))

main :: IO ()
main = putStrLn (show (True +++ True))
