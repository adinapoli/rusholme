-- #823: class-method sublist import selects the class and named method.
module Main where

import Lib (MyClass(myMethod))

main :: IO ()
main = putStrLn (show (myMethod True))
