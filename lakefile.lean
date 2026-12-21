import Lake
open System Lake DSL

/-
The package's configuration. Until 10d-fix-3 it was `lakefile.toml`; M10_PLAN 7.7 adds a C file
(`SolveBySat/c/spawn.c`, the solver started with `posix_spawn`), and a target that compiles C can only be written in a
Lean configuration (`lakefile.toml` has no build code). Every other setting is the TOML file's, as it was.
-/
package SolveBySat where
  version := v!"0.1.0"

/-- `SolveBySat/c/spawn.c`, compiled by the Lean toolchain's own `clang` with its flags (`buildLeanO`: the include
directory with `lean/lean.h`, `-fPIC`; no system C headers), so that a user needs nothing beyond elan. -/
target spawn.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "spawn.o"
  let srcJob ← inputTextFile <| pkg.dir / "SolveBySat" / "c" / "spawn.c"
  buildLeanO oFile srcJob

-- M10_PLAN 7.1 (10a-2): the tactic runs compiled, not in the interpreter, wherever the library is loaded.
-- 10d-fix-3: `spawn.o` is linked into the library's static library and into its shared library, which Lake loads (as a
-- plugin) for every file that imports `SolveBySat` from another library or package: the editor, `lake build`,
-- `lake lean`, and the test executables.
@[default_target]
lean_lib SolveBySat where
  precompileModules := true
  moreLinkObjs := #[spawn.o]

lean_lib TestUtil where
  roots := #[`Test.Util, `Test.Pin, `Test.M10Util]

lean_lib EvalLib where
  roots := #[`Test.EvalCommon, `Test.EvalNamed, `Test.M8Rules, `Test.M8Diag, `Test.MathBench, `Test.MathBench2, `Test.MathBench3, `Test.MathBench4]

lean_lib LeanTests where
  roots := #[`Test.M2, `Test.M3, `Test.M4Lean, `Test.M5Lean, `Test.M7Lean, `Test.M8Probe]

lean_lib SynthLib where
  roots := #[`Test.Synth, `Test.BenchForests]

lean_exe test_m0 where
  root := `Test.M0

lean_exe test_m1 where
  root := `Test.M1

lean_exe test_m4 where
  root := `Test.M4

lean_exe test_m5 where
  root := `Test.M5

lean_exe bench where
  root := `Test.Bench
  supportInterpreter := true

lean_exe eval_corpus where
  root := `Test.EvalCorpus
  supportInterpreter := true

lean_exe eval_run where
  root := `Test.EvalRun
  supportInterpreter := true

lean_exe eval_numerals where
  root := `Test.EvalNumerals
  supportInterpreter := true

lean_exe test_countonly where
  root := `Test.CountOnly
  supportInterpreter := true

lean_exe eval_scaling where
  root := `Test.EvalScaling
  supportInterpreter := true

lean_exe eval_pool where
  root := `Test.EvalPool
  supportInterpreter := true

lean_exe test_m8diag where
  root := `Test.M8DiagTest
  supportInterpreter := true

lean_exe m8b_dimacs73 where
  root := `Test.M8Dimacs73

lean_exe test_m9diff where
  root := `Test.M9Diff

lean_exe test_m9bdiff where
  root := `Test.M9bDiff

lean_exe test_m9a5diff where
  root := `Test.M9a5Diff

lean_exe test_m9cdiff where
  root := `Test.M9cDiff

lean_exe test_m9c2diff where
  root := `Test.M9c2Diff

lean_exe test_m9b2diff where
  root := `Test.M9b2Diff

/-- 10d-fix-3 step 5 (testing only): `Test/c/m10_reserve.c` (`eval/m10/fix3/reserve.c` until 10d-fix-4, M10_PLAN 7.8
follow-up 2), linked into `m10_spawncheck` alone. -/
target m10_reserve.o pkg : FilePath := do
  let srcJob ← inputTextFile <| pkg.dir / "Test" / "c" / "m10_reserve.c"
  buildLeanO (pkg.buildDir / "c" / "m10_reserve.o") srcJob

/-- 10d-fix-3 step 5: the recorded check of finding 3 (`eval/m10/fix3/spawncheck.py`). -/
lean_exe m10_spawncheck where
  root := `Test.M10SpawnCheck
  moreLinkObjs := #[m10_reserve.o]
