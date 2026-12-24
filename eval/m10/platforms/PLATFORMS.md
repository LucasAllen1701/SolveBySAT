# The platform check (10e-1, M10_PLAN 7.9)

`.github/workflows/platforms.yml`, started by hand on 24 December 2026 with `rev` = `69a88da` (10e-1's steps 2 to 4:
version 1.0.0). Each job, on a GitHub runner: elan from its official script with no default toolchain; a fresh project
(`lake +leanprover/lean4:v4.36.0 new probe lib`) that requires the package from git at `rev`; `lake update`; `lake build`,
of the project and then of the package (`SolveBySat`, `SolveBySat:shared`: a fresh library does not import it yet); and
`lake lean` on the README's three quick-start goals, taken verbatim from the README at `rev`.

## Results ([run 51474664471](https://github.com/LucasAllen1701/SolveBySAT/actions/runs/51474664471))

| platform | result | elan | new project (with the toolchain) | `lake update` | `lake build` (project + package) | `lake lean` |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Linux x86-64 (`ubuntu-latest`), the control | **pass** | 0 s | 17 s | 3 s | 1 + 66 s | 1 s, 3 of 3 goals |
| Linux arm64 (`ubuntu-24.04-arm`) | **pass** | 0 s | 11 s | 3 s | 1 + 90 s | 1 s, 3 of 3 goals |
| macOS arm64 (`macos-15`) | **pass** | 1 s | 20 s | 15 s | 2 + 104 s | 3 s, 3 of 3 goals |
| Windows x86-64 (`windows-latest`) | **fail** | 13 s | 54 s | 6 s | 3 s, then failed after 69 s | not reached |

Logs: `logs-<platform>/`, one file per step, `steps.txt` with each step's exit status and time; `summary.txt`.

## Windows: the build of the package fails

The step: `lake build SolveBySat SolveBySat:shared`, at `SolveBySat.Solver:dynlib` (`logs-windows-latest/5-build-package.log`):

```text
ld.lld: error: undefined symbol: solve_by_sat_spawn_available
ld.lld: error: undefined symbol: solve_by_sat_spawn
ld.lld: error: undefined symbol: solve_by_sat_try_wait
ld.lld: error: undefined symbol: solve_by_sat_kill
clang: error: linker command failed with exit code 1 (use -v to see invocation)
```

**The cause:** with `precompileModules`, Lake links a shared library for each module. `SolveBySat.Solver` declares the four
C functions of `SolveBySat/c/spawn.c`, whose object file is linked only into the whole library (`moreLinkObjs`), not into
the per-module ones (NOTES.md, 10d-fix-3). On Linux and macOS a shared library may be linked with symbols left undefined; a
Windows DLL may not, so the link fails. The C file itself is not named in any error. Nothing after this step was reached,
so whether the tactic would run on Windows once it is built is not known.

Not fixed, and no Lean or C code changed (7.9, decision 3): 1.0.0's README names Windows as not yet supported.

## What the check does not show

- The runners have other development tools installed (compilers among them), so a pass shows that elan's toolchain is
  enough only as far as the build uses it; Lake calls the toolchain's `clang`.
- macOS on Intel was not tested.

## The first run ([51474158620](https://github.com/LucasAllen1701/SolveBySAT/actions/runs/51474158620), `run1/`): two faults of the workflow

Same `rev`. Both Linux jobs passed. macOS did not start ("The configuration 'macos-14-arm64-us-default' is not supported":
GitHub no longer runs `macos-14`), so the job is now `macos-15`, also arm64. Windows stopped at elan's installer
(`-NoPrompt` was passed as a string, which it refuses), so the call was corrected. Then all four ran again.
