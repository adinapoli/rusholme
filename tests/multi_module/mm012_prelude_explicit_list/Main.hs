-- #823: a valid explicit Prelude import list still resolves its names.
module Main where

import Prelude (Bool(..), IO, putStrLn, show, (++), map, Num(..), Show(..))

main :: IO ()
main = putStrLn (show (map (\x -> x + 1) [1, 2] ++ []))
