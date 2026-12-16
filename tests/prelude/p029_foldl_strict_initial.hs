-- Prelude regression: strict `foldl'` must force its initial accumulator.
-- At element 3 `step` returns 99 without touching the accumulator.  Under
-- true call-by-need the old lazy definition
-- (`foldl' f z (x:xs) = foldl' f (f z x) xs`) would reach element 3 and
-- print 99; the strict definition forces the accumulator produced by the
-- first step (the initial `error`) and aborts (#954).  Higher-order argument
-- eagerness can also surface the error earlier on this runtime (#551).
module Main where

import Data.List

step :: Int -> Int -> Int
step acc x = case x of
    3 -> 99
    _ -> acc

main :: IO ()
main = print (foldl' step (error "forced" :: Int) [1, 2, 3 :: Int])
