-- Both operands are bottom: `seq` must report the first operand (#954).
module Main where

main :: IO ()
main = print (seq (error "a" :: Int) (error "b" :: Int))
