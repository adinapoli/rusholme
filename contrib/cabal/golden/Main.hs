{-# LANGUAGE DataKinds #-}

-- | Compiled golden driver for the patched Cabal RHC flavour (issue #1039,
-- slice B). It asserts the pure flavour/impl-info/renderer/option contracts
-- and exercises the configure probe, program DB, @HcPkg@ invocation and
-- package-DB monitor paths against a logging @rhc@ wrapper.
module Main (main) where

import Control.Monad (unless)
import Data.Char (isSpace)
import Data.List (dropWhileEnd, isInfixOf)
import qualified Data.Map as Map
import Distribution.Compiler
  ( CompilerFlavor (..)
  , CompilerId (..)
  , abiTagString
  , classifyCompilerFlavor
  , knownCompilerFlavors
  )
import Distribution.Package (packageName)
import Distribution.Parsec (simpleParsec)
import Distribution.Pretty (prettyShow)
import Distribution.Simple.Command (commandShowOptions)
import qualified Distribution.Simple.Configure as Configure
import Distribution.Simple.Compiler
  ( Compiler (..)
  , PackageDB
  , PackageDBStack
  , PackageDBX (..)
  , backpackSupported
  , unitIdSupported
  )
import Distribution.Simple.Flag (toFlag)
import qualified Distribution.Simple.GHC as GHC
import qualified Distribution.Simple.PackageIndex as PackageIndex
import Distribution.Simple.Program
  ( ConfiguredProgram (..)
  , Program (..)
  , ProgramInvocation (..)
  , builtinPrograms
  , defaultProgramDb
  , getProgramOutput
  , ghcProgram
  , lookupProgram
  , programPath
  , rhcPkgProgram
  , rhcProgram
  )
import Distribution.Simple.Program.GHC
  ( GhcMode (..)
  , GhcOptions (..)
  , GhcOptimisation (..)
  , ghcInvocation
  , packageDbArgsDb
  , renderGhcOptions
  )
import qualified Distribution.Simple.Program.HcPkg as HcPkg
import Distribution.Simple.Program.HcPkg (HcPkgInfo (..))
import qualified Distribution.Simple.RHC as RHC
import Distribution.Simple.Setup
  ( ConfigFlags (..)
  , configureCommand
  , defaultConfigFlags
  )
import Distribution.Utils.Path (makeSymbolicPath)
import Distribution.Verbosity (silent)
import Distribution.Version (mkVersion)
import Language.Haskell.Extension
  ( Extension (..)
  , KnownExtension (OverloadedStrings)
  , Language (Haskell2010)
  )
import System.Environment (getArgs)
import System.Exit (exitFailure)

main :: IO ()
main = do
  args <- getArgs
  (wrapperPath, invocationLogPath) <- case args of
    [wrapper, logPath] -> pure (wrapper, logPath)
    _ -> do
      putStrLn "usage: golden <rhc-wrapper> <invocation-log>"
      exitFailure

  -- Flavour parsing and pretty-printing.
  checkEq "classifyCompilerFlavor \"rhc\"" RHC (classifyCompilerFlavor "rhc")
  checkEq "prettyShow RHC" "rhc" (prettyShow RHC)
  checkTrue "RHC is in knownCompilerFlavors" (RHC `elem` knownCompilerFlavors)
  checkEq
    "simpleParsec \"rhc\" :: Maybe CompilerFlavor"
    (Just RHC)
    (simpleParsec "rhc" :: Maybe CompilerFlavor)
  checkEq
    "simpleParsec \"rhc-0.1\" :: Maybe CompilerFlavor is Nothing"
    (Nothing :: Maybe CompilerFlavor)
    (simpleParsec "rhc-0.1")
  checkEq
    "simpleParsec \"rhc-0.1.0\" :: Maybe CompilerId"
    (Just (CompilerId RHC (mkVersion [0, 1, 0])))
    (simpleParsec "rhc-0.1.0" :: Maybe CompilerId)
  checkEq
    "prettyShow (CompilerId RHC 0.1.0)"
    "rhc-0.1.0"
    (prettyShow (CompilerId RHC (mkVersion [0, 1, 0])))

  -- Constant implementation information.
  checkImplInfo "rhcImplInfo" RHC.rhcImplInfo

  -- Configure RHC through the combined and split 3.16 entry points.
  (comp, mbPlatform, _progdbCombined) <-
    RHC.configure silent (Just wrapperPath) Nothing defaultProgramDb
  platform <- case mbPlatform of
    Just p -> pure p
    Nothing -> failCheck "RHC.configure did not report a target platform"

  (compSplit, platformSplit, progdbNoPkg) <-
    Configure.configCompiler
      (Just RHC)
      (Just wrapperPath)
      defaultProgramDb
      silent
  checkEq "split configCompiler compilerId" (compilerId comp) (compilerId compSplit)
  checkEq "split configCompiler platform" (Just platform) (Just platformSplit)

  progdb <-
    Configure.configCompilerProgDb silent compSplit progdbNoPkg Nothing

  checkEq
    "configured CompilerId"
    (CompilerId RHC (mkVersion [0, 1, 0]))
    (compilerId compSplit)
  checkEq "compilerCompat is empty" [] (compilerCompat compSplit)
  checkEq
    "compilerLanguages is exactly Haskell2010"
    [(Haskell2010, "-XHaskell2010")]
    (compilerLanguages compSplit)
  checkEq "abiTagString is empty for matching Project Unit Id" "" (abiTagString (compilerAbiTag compSplit))
  checkEq "prettyShow compilerAbiTag is empty" "" (prettyShow (compilerAbiTag compSplit))
  checkEq
    "compilerProperties Project Unit Id"
    (Just "rhc-0.1.0")
    (Map.lookup "Project Unit Id" (compilerProperties compSplit))
  checkEq
    "compilerProperties Project version"
    (Just "0.1.0")
    (Map.lookup "Project version" (compilerProperties compSplit))
  checkTrue "unitIdSupported" (unitIdSupported compSplit)
  checkEq "backpackSupported" False (backpackSupported compSplit)
  let extensionList = map fst (compilerExtensions compSplit)
  checkTrue
    "compilerExtensions contains EnableExtension OverloadedStrings"
    (EnableExtension OverloadedStrings `elem` extensionList)
  checkTrue
    "compilerExtensions contains DisableExtension OverloadedStrings"
    (DisableExtension OverloadedStrings `elem` extensionList)

  -- Version independence of getImplInfo. The modified RHC compiler must still
  -- use rhcImplInfo (capabilities are not derived from the version number).
  checkImplInfo "getImplInfo configured RHC" (GHC.getImplInfo compSplit)
  let modifiedCompiler =
        compSplit
          { compilerId = CompilerId RHC (mkVersion [9, 99, 0])
          }
  checkImplInfo
    "getImplInfo modified-version RHC"
    (GHC.getImplInfo modifiedCompiler)

  -- Package-database argument rendering (pure).
  checkEq
    "packageDbArgsDb [Global, User]"
    []
    (packageDbArgsDb [GlobalPackageDB, UserPackageDB])
  checkEq
    "packageDbArgsDb [Global, Specific]"
    ["-no-user-package-db", "-package-db", "/db"]
    (packageDbArgsDb [GlobalPackageDB, SpecificPackageDB "/db"])
  checkEq
    "packageDbArgsDb [Global, User, Specific]"
    ["-package-db", "/db"]
    (packageDbArgsDb [GlobalPackageDB, UserPackageDB, SpecificPackageDB "/db"])
  checkEq
    "packageDbArgsDb ordered full stack"
    [ "-clear-package-db"
    , "-package-db"
    , "/db1"
    , "-global-package-db"
    , "-user-package-db"
    , "-package-db"
    , "/db2"
    ]
    ( packageDbArgsDb
        [ SpecificPackageDB "/db1"
        , GlobalPackageDB
        , UserPackageDB
        , SpecificPackageDB "/db2"
        ]
    )

  -- GHC-style option rendering and ghcInvocation.
  let goldenDb :: PackageDB
      goldenDb = SpecificPackageDB (makeSymbolicPath "/tmp/rhc-golden-db")
      ghcOpts =
        mempty
          { ghcOptMode = toFlag GhcModeMake
          , ghcOptOptimisation = toFlag GhcNoOptimisation
          , ghcOptCabal = toFlag True
          , ghcOptHideAllPackages = toFlag True
          , ghcOptWarnMissingHomeModules = toFlag True
          , ghcOptThisUnitId = toFlag "rhc-cabal-golden-0.1.0"
          , ghcOptLanguage = toFlag Haskell2010
          , ghcOptOutputDir = toFlag (makeSymbolicPath "/tmp/rhc-golden-out")
          , ghcOptPackageDBs = [GlobalPackageDB, goldenDb]
          }
      rendered = renderGhcOptions compSplit platform ghcOpts
  checkTrue ("renderGhcOptions contains --make: " ++ show rendered) ("--make" `elem` rendered)
  checkTrue "renderGhcOptions contains -O0" ("-O0" `elem` rendered)
  checkTrue
    "renderGhcOptions contains -fbuilding-cabal-package"
    ("-fbuilding-cabal-package" `elem` rendered)
  checkTrue
    "renderGhcOptions contains -hide-all-packages"
    ("-hide-all-packages" `elem` rendered)
  checkTrue
    "renderGhcOptions contains -Wmissing-home-modules"
    ("-Wmissing-home-modules" `elem` rendered)
  checkTrue
    "renderGhcOptions contains adjacent -this-unit-id and unit id"
    (["-this-unit-id", "rhc-cabal-golden-0.1.0"] `isInfixOf` rendered)
  checkTrue
    "renderGhcOptions contains -XHaskell2010"
    ("-XHaskell2010" `elem` rendered)
  checkTrue
    "renderGhcOptions contains adjacent -outputdir and path"
    (["-outputdir", "/tmp/rhc-golden-out"] `isInfixOf` rendered)
  checkTrue
    "renderGhcOptions contains package-db flags"
    ( ["-no-user-package-db", "-package-db", "/tmp/rhc-golden-db"]
        `isInfixOf` rendered
    )

  -- ProgramDb registrations and post-configuration attributes.
  checkEq "rhcProgram name" "rhc" (programName rhcProgram)
  checkEq "rhcPkgProgram name" "rhc-pkg" (programName rhcPkgProgram)
  let builtinNames = map programName builtinPrograms
  checkTrue "rhcProgram is in builtinPrograms" ("rhc" `elem` builtinNames)
  checkTrue "rhcPkgProgram is in builtinPrograms" ("rhc-pkg" `elem` builtinNames)

  rhcProg <- requireConfigured "rhcProgram" (lookupProgram rhcProgram progdb)
  rhcPkgProg <- requireConfigured "rhcPkgProgram" (lookupProgram rhcPkgProgram progdb)
  ghcSlotProg <- requireConfigured "ghcProgram slot" (lookupProgram ghcProgram progdb)

  checkEq "configured rhc path" wrapperPath (programPath rhcProg)
  checkEq "configured rhc default args" ["-package-env=-"] (programDefaultArgs rhcProg)
  checkEq
    "configured rhc version"
    (Just (mkVersion [0, 1, 0]))
    (programVersion rhcProg)
  checkEq "configured rhc-pkg path" wrapperPath (programPath rhcPkgProg)
  checkEq "configured rhc-pkg default args" ["pkg"] (programDefaultArgs rhcPkgProg)
  checkEq
    "configured rhc-pkg version"
    (Just (mkVersion [0, 1, 0]))
    (programVersion rhcPkgProg)
  checkEq "ghcProgram slot path" wrapperPath (programPath ghcSlotProg)
  checkEq
    "ghcProgram slot default args"
    ["-package-env=-"]
    (programDefaultArgs ghcSlotProg)

  inv <- ghcInvocation silent ghcSlotProg compSplit platform Nothing ghcOpts
  checkEq "ghcInvocation path" wrapperPath (progInvokePath inv)
  checkEq
    "ghcInvocation args prefixed by -package-env=-"
    ["-package-env=-"]
    (take 1 (progInvokeArgs inv))
  checkTrue
    "ghcInvocation args contain rendered options"
    (rendered `isInfixOf` progInvokeArgs inv)

  -- HcPkg invocation argv through the configured rhc pkg program.
  let hcPkgInfo =
        HcPkgInfo
          { hcPkgProgram = rhcPkgProg
          , noPkgDbStack = False
          , noVerboseFlag = False
          , flagPackageConf = False
          , supportsDirDbs = True
          , requiresDirDbs = True
          , nativeMultiInstance = True
          , recacheMultiInstance = True
          , suppressFilesCheck = True
          }
      globalPkgDb :: PackageDB
      globalPkgDb = GlobalPackageDB
      specificPkgDb :: PackageDB
      specificPkgDb =
        SpecificPackageDB (makeSymbolicPath "/tmp/rhc-golden-specific-db")
      dumpInvocation = HcPkg.dumpInvocation hcPkgInfo silent Nothing globalPkgDb
      initInvocation =
        HcPkg.initInvocation hcPkgInfo silent "/tmp/rhc-golden-init-db"
      recacheInvocation =
        HcPkg.recacheInvocation hcPkgInfo silent Nothing specificPkgDb
  checkEq "HcPkg.dumpInvocation path" wrapperPath (progInvokePath dumpInvocation)
  checkEq
    "HcPkg.dumpInvocation args"
    ["pkg", "dump", "--global", "-v0"]
    (progInvokeArgs dumpInvocation)
  checkEq "HcPkg.initInvocation path" wrapperPath (progInvokePath initInvocation)
  checkEq
    "HcPkg.initInvocation args"
    ["pkg", "init", "/tmp/rhc-golden-init-db", "-v0"]
    (progInvokeArgs initInvocation)
  checkEq
    "HcPkg.recacheInvocation path"
    wrapperPath
    (progInvokePath recacheInvocation)
  checkEq
    "HcPkg.recacheInvocation args"
    [ "pkg"
    , "recache"
    , "--package-db=/tmp/rhc-golden-specific-db"
    , "-v0"
    ]
    (progInvokeArgs recacheInvocation)

  -- Monitor files and installed package readback.
  let monitorDbs :: PackageDBStack
      monitorDbs =
        [ GlobalPackageDB
        , UserPackageDB
        , SpecificPackageDB (makeSymbolicPath "/tmp/rhc-golden-specific-db")
        ]
  monitorFiles <-
    Configure.getInstalledPackagesMonitorFiles
      silent
      compSplit
      Nothing
      monitorDbs
      progdb
      platform
  globalDbOut <-
    getProgramOutput silent rhcProg ["--print-global-package-db"]
  let expectedGlobalMonitor =
        dropWhileEnd isSpace globalDbOut ++ "/package.cache"
      expectedSpecificMonitor = "/tmp/rhc-golden-specific-db/package.cache"
  checkEq
    "getInstalledPackagesMonitorFiles omits UserPackageDB and prefixes package.cache"
    [expectedGlobalMonitor, expectedSpecificMonitor]
    monitorFiles

  let installedDb :: PackageDB
      installedDb = GlobalPackageDB
  installedIndex <-
    Configure.getInstalledPackages
      silent
      compSplit
      Nothing
      [installedDb]
      progdb
  let installedPackages = PackageIndex.allPackages installedIndex
      installedNames = map (prettyShow . packageName) installedPackages
  checkTrue
    ("getInstalledPackages parses at least one boot package: " ++ show installedNames)
    (not (null installedPackages))
  checkTrue
    ("getInstalledPackages contains base: " ++ show installedNames)
    ("base" `elem` installedNames)

  -- Wrapper invocation log contract.
  logContents <- readFile invocationLogPath
  length logContents `seq` pure ()
  let logLines = lines logContents
      requireLine line =
        checkTrue
          ("wrapper invocation log missing: " ++ show line ++ " in " ++ show logLines)
          (line `elem` logLines)
  requireLine "--numeric-version"
  requireLine "-package-env=- --supported-languages"
  requireLine "-package-env=- --info"
  requireLine "-package-env=- --print-global-package-db"
  requireLine "-package-env=- --print-libdir"
  requireLine "pkg dump --global -v0"

  -- configureOptions exposes --rhc for --compiler=rhc.
  let configFlags =
        (defaultConfigFlags defaultProgramDb)
          { configHcFlavor = toFlag RHC
          }
      configureShown =
        commandShowOptions (configureCommand defaultProgramDb) configFlags
  checkTrue
    ("commandShowOptions configure contains --rhc: " ++ show configureShown)
    ("--rhc" `elem` configureShown)

  putStrLn "rhc-cabal-golden: PASS"

-- ---------------------------------------------------------------------------
-- Assertion helpers
-- ---------------------------------------------------------------------------

checkTrue :: String -> Bool -> IO ()
checkTrue label ok =
  unless ok (failCheck label)

checkEq :: (Eq a, Show a) => String -> a -> a -> IO ()
checkEq label expected actual =
  unless (expected == actual) $
    failCheck
      ( label
          ++ ": expected "
          ++ show expected
          ++ ", got "
          ++ show actual
      )

failCheck :: String -> IO a
failCheck msg = do
  putStrLn ("rhc-cabal-golden: FAILED: " ++ msg)
  exitFailure

requireConfigured :: String -> Maybe ConfiguredProgram -> IO ConfiguredProgram
requireConfigured label mbProg =
  case mbProg of
    Just prog -> pure prog
    Nothing -> do
      putStrLn ("rhc-cabal-golden: FAILED: missing configured program " ++ label)
      exitFailure

checkImplInfo :: String -> GHC.GhcImplInfo -> IO ()
checkImplInfo label info = do
  checkEq (label ++ ".supportsHaskell2010") True (GHC.supportsHaskell2010 info)
  checkEq (label ++ ".supportsGHC2021") False (GHC.supportsGHC2021 info)
  checkEq (label ++ ".supportsGHC2024") False (GHC.supportsGHC2024 info)
  checkEq (label ++ ".reportsNoExt") False (GHC.reportsNoExt info)
  checkEq (label ++ ".alwaysNondecIndent") False (GHC.alwaysNondecIndent info)
  checkEq (label ++ ".flagGhciScript") False (GHC.flagGhciScript info)
  checkEq (label ++ ".flagProfAuto") False (GHC.flagProfAuto info)
  checkEq (label ++ ".flagProfLate") False (GHC.flagProfLate info)
  checkEq (label ++ ".flagPackageConf") False (GHC.flagPackageConf info)
  checkEq (label ++ ".flagDebugInfo") False (GHC.flagDebugInfo info)
  checkEq (label ++ ".flagHie") False (GHC.flagHie info)
  checkEq (label ++ ".supportsDebugLevels") False (GHC.supportsDebugLevels info)
  checkEq (label ++ ".supportsPkgEnvFiles") False (GHC.supportsPkgEnvFiles info)
  checkEq (label ++ ".flagWarnMissingHomeModules") True (GHC.flagWarnMissingHomeModules info)
  checkEq (label ++ ".unitIdForExes") True (GHC.unitIdForExes info)
