{-# LANGUAGE NoImplicitPrelude #-}
-- | RHC.Prim — innermost boot package.
--
-- Houses every `foreign import prim` declaration: the raw doorway
-- into Rusholme's PrimOp registry.  Code above this module never
-- speaks primops directly; it imports the wrappers here.
--
-- Mirrors GHC's `ghc-prim` in role, not in naming — our primop ABI
-- is ours (`add_Int`, not `+#`), so we keep an `RHC.*` namespace
-- here and mirror GHC's *public* surface (`GHC.*`, `Data.*`, …) one
-- layer up.
--
-- Invariant: this is the only module that contains `foreign import
-- prim`.  `GHC.Base` and `base` may import from here; nothing
-- imports the other way.
module RHC.Prim
    ( primAddInt, primSubInt, primMulInt, primNegInt, primAbsInt
    , primQuotInt, primRemInt
    , primEqInt, primNeInt, primLtInt, primLeInt, primGtInt, primGeInt
    , primAddDouble, primSubDouble, primMulDouble, primDivDouble, primNegDouble
    , primSqrtDouble, primExpDouble, primLogDouble, primPowDouble
    , primSinDouble, primCosDouble, primTanDouble
    , primAsinDouble, primAcosDouble, primAtanDouble
    , primSinhDouble, primCoshDouble, primTanhDouble
    , primEqDouble, primNeDouble, primLtDouble, primLeDouble, primGtDouble, primGeDouble
    , intToDouble, doubleToInt
    , primShowDouble
    , primPutChar, primPutStr, primPutStrLn
    , primPureIO
    , primError
    , primSeq
    , intToChar, charToInt
    ) where

-- ── Integer arithmetic ───────────────────────────────────────────────

foreign import prim "add_Int"   primAddInt   :: Int -> Int -> Int
foreign import prim "sub_Int"   primSubInt   :: Int -> Int -> Int
foreign import prim "mul_Int"   primMulInt   :: Int -> Int -> Int
foreign import prim "neg_Int"   primNegInt   :: Int -> Int
foreign import prim "abs_Int"   primAbsInt   :: Int -> Int
foreign import prim "quot_Int"  primQuotInt  :: Int -> Int -> Int
foreign import prim "rem_Int"   primRemInt   :: Int -> Int -> Int

-- ── Integer comparisons ──────────────────────────────────────────────

foreign import prim "eq_Int"    primEqInt    :: Int -> Int -> Bool
foreign import prim "ne_Int"    primNeInt    :: Int -> Int -> Bool
foreign import prim "lt_Int"    primLtInt    :: Int -> Int -> Bool
foreign import prim "le_Int"    primLeInt    :: Int -> Int -> Bool
foreign import prim "gt_Int"    primGtInt    :: Int -> Int -> Bool
foreign import prim "ge_Int"    primGeInt    :: Int -> Int -> Bool

-- ── Double arithmetic ────────────────────────────────────────────────

foreign import prim "add_Double" primAddDouble :: Double -> Double -> Double
foreign import prim "sub_Double" primSubDouble :: Double -> Double -> Double
foreign import prim "mul_Double" primMulDouble :: Double -> Double -> Double
foreign import prim "div_Double" primDivDouble :: Double -> Double -> Double
foreign import prim "neg_Double" primNegDouble :: Double -> Double

-- ── Double transcendental functions (libm; #895) ─────────────────────

foreign import prim "sqrt_Double" primSqrtDouble :: Double -> Double
foreign import prim "exp_Double"  primExpDouble  :: Double -> Double
foreign import prim "log_Double"  primLogDouble  :: Double -> Double
foreign import prim "pow_Double"  primPowDouble  :: Double -> Double -> Double
foreign import prim "sin_Double"  primSinDouble  :: Double -> Double
foreign import prim "cos_Double"  primCosDouble  :: Double -> Double
foreign import prim "tan_Double"  primTanDouble  :: Double -> Double
foreign import prim "asin_Double" primAsinDouble :: Double -> Double
foreign import prim "acos_Double" primAcosDouble :: Double -> Double
foreign import prim "atan_Double" primAtanDouble :: Double -> Double
foreign import prim "sinh_Double" primSinhDouble :: Double -> Double
foreign import prim "cosh_Double" primCoshDouble :: Double -> Double
foreign import prim "tanh_Double" primTanhDouble :: Double -> Double

-- ── Double comparisons ───────────────────────────────────────────────

foreign import prim "eq_Double" primEqDouble :: Double -> Double -> Bool
foreign import prim "ne_Double" primNeDouble :: Double -> Double -> Bool
foreign import prim "lt_Double" primLtDouble :: Double -> Double -> Bool
foreign import prim "le_Double" primLeDouble :: Double -> Double -> Bool
foreign import prim "gt_Double" primGtDouble :: Double -> Double -> Bool
foreign import prim "ge_Double" primGeDouble :: Double -> Double -> Bool

-- ── Double ↔ Int ─────────────────────────────────────────────────────

foreign import prim "intToDouble" intToDouble :: Int -> Double
foreign import prim "doubleToInt" doubleToInt :: Double -> Int

-- ── Double rendering ─────────────────────────────────────────────────
-- Renders via the RTS (Zig's shortest-round-trip float formatter); see
-- `instance Show Double` in GHC.Base (#883).

foreign import prim "showDouble" primShowDouble :: Double -> [Char]

-- ── Character ↔ Int ──────────────────────────────────────────────────

foreign import prim "intToChar" intToChar    :: Int -> Char
foreign import prim "charToInt" charToInt    :: Char -> Int

-- ── IO ───────────────────────────────────────────────────────────────

foreign import prim "putChar_"      primPutChar  :: Char -> IO ()
foreign import prim "primPutStr"    primPutStr   :: [Char] -> IO ()
foreign import prim "primPutStrLn"  primPutStrLn :: [Char] -> IO ()

-- `pure` at `IO`.  An `IO a` action is represented by the value its GRIN
-- Bind yields, so injecting a pure value into IO is the identity (#926).
foreign import prim "primPureIO"    primPureIO   :: a -> IO a

-- ── Diverging ────────────────────────────────────────────────────────

foreign import prim "error"     primError    :: [Char] -> a
foreign import prim "seq"       primSeq      :: a -> b -> b
