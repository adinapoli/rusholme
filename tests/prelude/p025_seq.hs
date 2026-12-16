-- Prelude regression: `seq` returns its second argument while forcing the
-- first to WHNF (#954).  Strictness of `foldl'` is then observable through
-- the values it produces.
module Main where

import Data.List

main :: IO ()
main = do
    print (seq (1 :: Int) (42 :: Int))
    print (seq "hello" (7 :: Int))
    print (seq (1 + 2) (foldl' (+) 0 [1, 2, 3 :: Int]))
