-- A parameter named `seq` shadows the Prelude primitive; demand analysis must
-- not mark its argument strict just because the head's base name is "seq"
-- (#954).
module Main where

f :: (Int -> Int -> Int) -> Int -> Int
f seq y = seq 1 y

main :: IO ()
main = print (f (\a b -> a) (error "lazy-arg" :: Int))
