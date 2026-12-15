module Main where

-- #940: `pure` is an ordinary Applicative class method and must work when
-- reached through a dictionary parameter for a higher-kinded class declared
-- in another module.  The backend used to intercept any call named `pure`
-- and return its first argument (the dictionary) instead of the value.

retz :: Applicative f => b -> f b
retz z = pure z

main :: IO ()
main = print (retz (5 :: Int) :: Maybe Int)
