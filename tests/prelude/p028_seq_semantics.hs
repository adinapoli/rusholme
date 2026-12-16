-- Prelude regression: `seq` semantics beyond basic forcing (#954).
-- Covers partial/unapplied `seq`, application via `$`, WHNF-only forcing
-- (constructor/list fields stay lazy), and over-application.
module Main where

data Box = Box Int

p :: Int -> Int
p = seq (error "partial")

main :: IO ()
main = do
    print (seq (1 :: Int) $ (5 :: Int))
    print (seq (Just (error "field")) (42 :: Int))
    let b = Box (error "thunk-field")
    print (seq b (7 :: Int))
    let xs = (1 :: Int) : error "tail-field"
    print (seq xs (11 :: Int))
    print (seq p (23 :: Int))
    print (seq (1 :: Int) id (9 :: Int))
    let s = seq
    print (s (1 :: Int) (8 :: Int))
