-- A user-defined top-level `seq` in a NoImplicitPrelude module is an
-- ordinary function of any arity, never the compiler primitive (#954).
{-# LANGUAGE NoImplicitPrelude #-}
module Main where

foreign import prim "putStrLn" primPutStrLn :: String -> IO ()
foreign import prim "add_Int" primAddInt :: Int -> Int -> Int
foreign import prim "eq_Int" primEqInt :: Int -> Int -> Bool

data Bool = False | True

seq :: Int -> Int -> Int -> Int
seq a b c = primAddInt (primAddInt a b) c

main :: IO ()
main = case primEqInt (seq 1 2 3) 6 of
    True -> primPutStrLn "yes"
    False -> primPutStrLn "no"
