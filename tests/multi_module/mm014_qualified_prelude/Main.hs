-- #823: `import qualified Prelude` suppresses the implicit Prelude but must
-- not leave wired-in or interface-seeded Prelude names visible unqualified.
module Main where

import qualified Prelude

main = putStrLn "x"
