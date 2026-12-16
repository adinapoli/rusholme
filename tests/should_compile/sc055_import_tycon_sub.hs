-- #823: T(..) and T(C1, C2) constructor lists in import specs.
{-# LANGUAGE NoImplicitPrelude #-}
module Foo where

import GHC.Base (Bool(..), Maybe(Just, Nothing), Either(..), Ordering)
-- #823: class-method sublists use varids, not conids.
import Some.Mod (MyClass(myMethod), Wrap(..))
-- #823: class-method sublists also accept parenthesised operator methods.
import Some.Mod (Monad((>>=)), Applicative((<*>)), MyClass((+++), myMethod))
-- #823: operator import specs for reserved-symbol tokens.
import Prelude (Num((-)))
import Data.Function ((.))
import Control.Applicative ((<!>), (!))
-- #823: constructor operator import specs (consym) emit a Con spec.
import Data.List ((:))
