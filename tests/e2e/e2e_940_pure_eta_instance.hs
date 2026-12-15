module Main where

-- #940: an eta-expanded `pure` instance method must survive whole-program
-- compilation both when called at a concrete dictionary and when reached
-- through a dictionary parameter.

data Box a = Box a

instance Functor Box where
  fmap f (Box x) = Box (f x)

instance Applicative Box where
  pure x = Box x
  Box f <*> Box x = Box (f x)

unbox :: Box a -> a
unbox (Box x) = x

retz :: Applicative f => b -> f b
retz z = pure z

main :: IO ()
main = do
  print (unbox (pure (6 :: Int) :: Box Int))
  print (unbox (retz (5 :: Int) :: Box Int))
