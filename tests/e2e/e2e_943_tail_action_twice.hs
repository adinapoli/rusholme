-- #943/#939: the first `act` is the LHS of structural `>>` (performed by
-- `performAction`); the second is the block's tail action value, performed by
-- the native-main entry wrapper.  Each performance re-runs the effect (a
-- perform never updates the thunk).  GHC prints "x" twice.
main :: IO ()
main = do
  let act = putStrLn "x"
  act
  act
