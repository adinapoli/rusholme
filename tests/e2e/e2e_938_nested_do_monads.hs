module Main where

-- #938: nested do-blocks of different monads must get independent monad
-- metavariables instead of sharing the enclosing block's.

nestedMaybe :: Maybe Int
nestedMaybe = do
  x <- Just (1 :: Int)
  y <- do
    a <- Just (x + 1)
    return (a * 2)
  return (x + y)

main :: IO ()
main = do
  print (do { x <- Just (1 :: Int); return (x + 1) })
  print nestedMaybe
  print (do { n <- [1, 2, 3 :: Int]; return (n * 10) })
