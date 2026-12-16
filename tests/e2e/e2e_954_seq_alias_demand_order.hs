-- Canonical `seq` reached through a let alias must keep the
-- first-operand-only demand rule and error order (#954).
module Main where

f :: Int -> Int -> Int
f y x = let s = seq in s x y

main :: IO ()
main = print (f (error "y" :: Int) (error "x" :: Int))
