-- Regression test for #976: runtime-zero divisor on native backend must
-- terminate with a structured runtime error, not SIGFPE/garbage.
module Main where

f :: Int -> Int -> Int
f x y = quot x y

main :: IO ()
main = print (f 7 0)
