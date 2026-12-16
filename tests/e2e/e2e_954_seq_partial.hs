-- Partial `seq` is a closure: it must not force its first operand until the
-- closure is applied (#954).  The first print succeeds; `p 23` then errors.
module Main where

p :: Int -> Int
p = seq (error "partial")

main :: IO ()
main = do
    print (seq p (23 :: Int))
    print (p 23)
