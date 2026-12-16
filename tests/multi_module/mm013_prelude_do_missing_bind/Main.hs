-- #823: do-notation resolves >>= through the Prelude import spec; a
-- non-final generator needs >>=, so omitting it must yield E003 rather than
-- falling back to the wired-in method name.
module Main where

import Prelude (IO, putStrLn, Maybe(..))

main :: IO ()
main = do
  x <- Just ()
  putStrLn "x"
