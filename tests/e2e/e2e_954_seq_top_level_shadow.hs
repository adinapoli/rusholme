-- A user-defined top-level `seq` in a module with the implicit Prelude is
-- shadowable and is an ordinary function, not the compiler primitive (#954).
module Main where

seq :: Int -> Int -> Int
seq a b = b

main :: IO ()
main = print (seq (error "first-operand" :: Int) 7)
