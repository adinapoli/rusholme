-- Regression test for #976: an unevaluated division-by-zero thunk must not
-- abort the program. Division is deliberately excluded from thunk speculation.
module Main where

main :: IO ()
main = let x = div (7 :: Int) 0 in putStrLn "ok"
