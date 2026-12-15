-- Regression test for #976: constant-zero divisor on native backend must
-- terminate with a structured runtime error, not SIGFPE/garbage.
module Main where

main :: IO ()
main = print (div (7 :: Int) 0)
