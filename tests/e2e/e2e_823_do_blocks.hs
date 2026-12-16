module Main where

-- Regression test for #823:
--   * single-statement `do { e }` and `do { let ...; e }` blocks need no
--     `>>=`/`>>` and must infer as their final expression (not `m a`);
--   * local operators shadowing Prelude's `(>>)`/`(>>=)` must be called by
--     do-block desugaring rather than rewritten to the wired-in names.
import Prelude hiding ((>>), (>>=))

singleUnit :: ()
singleUnit = do { () }

letThenExpr :: Int
letThenExpr = do
  let x = 5
  x

-- Zero-constraint local operators: the desugarer must preserve these names.
(>>) :: Maybe Int -> Maybe Int -> Maybe Int
(>>) _ _ = Nothing

(>>=) :: Maybe Int -> (Int -> Maybe Int) -> Maybe Int
(>>=) _ _ = Nothing

thenBlock :: Maybe Int
thenBlock = do
  Just 1
  Just 2

bindBlock :: Maybe Int
bindBlock = do
  x <- Just 1
  Just x

main :: IO ()
main = putStrLn (show (letThenExpr, thenBlock, bindBlock))
