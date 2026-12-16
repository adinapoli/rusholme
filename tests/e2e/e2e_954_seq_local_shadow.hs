-- A local/parameter binding named `seq` shadows the Prelude primitive and
-- must be applied as an ordinary function (#954).
module Main where

f :: (Int -> Int -> Int) -> Int
f seq = seq 1 2

main :: IO ()
main = print (f (+))
