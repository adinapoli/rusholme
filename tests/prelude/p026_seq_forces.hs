-- Prelude regression: `seq` is not a no-op — forcing its first argument
-- must propagate an error and stop the program (#954).
module Main where

main :: IO ()
main = do
    putStrLn "before"
    print (seq (error "seq forced") (42 :: Int))
