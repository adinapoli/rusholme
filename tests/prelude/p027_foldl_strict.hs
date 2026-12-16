-- Prelude regression: `Data.List.foldl'` forces each intermediate
-- accumulator via `seq`.  The second fold reaches element 3 lazily and
-- would return 99; a strict fold forces the accumulator produced at
-- element 2 first and errors there (#954).
module Main where

import Data.List

step :: Int -> Int -> Int
step acc x = case x of
    3 -> 99
    2 -> error "foldl' forced accumulator"
    _ -> acc

main :: IO ()
main = do
    print (foldl' (+) 0 [1, 2, 3, 4, 5 :: Int])
    print (foldl' step 0 [1, 2, 3 :: Int])
