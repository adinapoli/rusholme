-- #943: the tail action value of a do block must be performed at program
-- entry.  Before the fix this printed nothing and leaked the action thunk
-- pointer into main's exit status; GHC prints "x".
main :: IO ()
main = do
  let act = putStrLn "x"
  act
