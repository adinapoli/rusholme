-- Demand analysis must not treat a user-defined top-level `seq` as strict
-- in every argument: the second operand stays lazy (#954).
module Main where

seq :: Int -> Int -> Int
seq a b = a

main :: IO ()
main = print (seq 1 (error "second-operand" :: Int))
