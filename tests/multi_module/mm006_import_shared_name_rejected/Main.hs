-- #823: `import Lib (T)` names only the type, so the constructor T must
-- not be in term scope.
module Main where

import Lib (T)

value = T

main :: IO ()
main = putStrLn "unreachable"
