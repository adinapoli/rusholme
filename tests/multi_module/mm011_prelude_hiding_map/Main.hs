-- #823: a hidden Prelude function driven by the wired-in table is rejected.
module Main where

import Prelude hiding (map)

main :: IO ()
main = putStrLn (show (map True))
