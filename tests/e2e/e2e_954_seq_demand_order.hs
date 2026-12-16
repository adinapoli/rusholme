-- Demand analysis must keep `seq`'s second operand lazy: callers must not
-- evaluate `y` eagerly before `seq x y` forces `x` (#954).
module Main where

f :: Int -> Int -> Int
f y x = seq x y

main :: IO ()
main = print (f (error "y" :: Int) (error "x" :: Int))
