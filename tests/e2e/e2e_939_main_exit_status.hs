-- Characterisation test for native `main`'s process exit status and for
-- performing the tail action value of a do block (#943).
--
-- `main`'s tail value here is a bare variable bound to an IO action, which
-- is pointer-typed at the LLVM boundary.  Returning it raw emitted
-- `ret ptr` inside `define i32 @main()` — rejected by the LLVM verifier —
-- and leaked the pointer's low bits as the exit code: this program exited
-- 200 before the guard in `translateReturn`.  The harness asserts exit 0,
-- so the regression cannot come back unnoticed.
--
-- The tail action is performed by the native-main entry wrapper (#943), so
-- both occurrences of `act` run and the output matches GHC.  Action values
-- consumed by a plain force still memoise, tracked separately in
-- https://github.com/adinapoli/rusholme/issues/944.
main :: IO ()
main = do
  putStrLn "start"
  let act = putStrLn "x"
  act
  act
