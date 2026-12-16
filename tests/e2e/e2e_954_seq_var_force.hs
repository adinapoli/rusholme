-- `seq` on a variable bound to a bottom thunk must force that thunk (#954).
module Main where

main :: IO ()
main =
    let x = error "forced-thunk" :: Int
    in print (seq x (42 :: Int))
