-- `seq` with a direct `error` in its second operand must compile and run
-- correctly at the default -O2 (#954).
module Main where

main :: IO ()
main = do
    putStrLn "before"
    print (seq (1 :: Int) (error "boom" :: Int))
