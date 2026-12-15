-- Prelude regression: Haskell 2010 §6.4.2 division semantics.  `div`
-- rounds toward negative infinity and `mod` takes the divisor's sign;
-- `quot` truncates toward zero and `rem` takes the dividend's sign (#972).
module Main where

main :: IO ()
main = do
    -- div/mod: floor division, remainder takes the divisor's sign.
    print (div (7 :: Int) 2)
    print (mod (7 :: Int) 2)
    print (div (-7 :: Int) 2)
    print (mod (-7 :: Int) 2)
    print (div (7 :: Int) (-2))
    print (mod (7 :: Int) (-2))
    print (div (-7 :: Int) (-2))
    print (mod (-7 :: Int) (-2))
    -- quot/rem: truncating division, remainder takes the dividend's sign.
    print (quot (7 :: Int) 2)
    print (rem (7 :: Int) 2)
    print (quot (-7 :: Int) 2)
    print (rem (-7 :: Int) 2)
    print (quot (7 :: Int) (-2))
    print (rem (7 :: Int) (-2))
    print (quot (-7 :: Int) (-2))
    print (rem (-7 :: Int) (-2))
    -- Exact division with opposite signs must not decrement the quotient.
    print (div (-8 :: Int) 2)
    print (mod (-8 :: Int) 2)
    print (quot (-8 :: Int) 2)
    print (rem (-8 :: Int) 2)
    print (div (8 :: Int) (-2))
    print (mod (8 :: Int) (-2))
    print (quot (8 :: Int) (-2))
    print (rem (8 :: Int) (-2))
    -- Zero dividend with a negative divisor stays zero.
    print (div (0 :: Int) (-2))
    print (mod (0 :: Int) (-2))
    print (quot (0 :: Int) (-2))
    print (rem (0 :: Int) (-2))
