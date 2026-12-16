-- #823: `import Prelude ()` imports no Prelude names.
module Main where

import Prelude ()

main :: IO ()
main = putStrLn "empty"
