-- #823: a hidden Prelude function must be out of scope (E003, not an internal
-- typechecker error).
module Main where

import Prelude hiding (putStrLn)

main :: IO ()
main = putStrLn "hidden"
