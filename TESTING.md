# Testing `solve_by_sat` (milestone 10, stage 10d)

This file is for the owner's testing (M10_PLAN 5). You try the tactic on goals of your own, from `README.md` alone, and
write each finding below. Claude reads them and proposes the fixes (stage 10d-fix).

## Setting up

Until the merge (10e) the milestone 10 features are only on branch `m10`, so the project must require `rev = "m10"`,
not `"main"`.

1. Make a fresh Lake project outside this repository, on Lean 4.36.0:

   ```sh
   lake +leanprover/lean4:v4.36.0 new mytests lib
   cd mytests
   ```

   Its `lean-toolchain` must read `leanprover/lean4:v4.36.0`.

2. Add the package to its `lakefile.toml` (the README's Installation, with only `rev` changed):

   ```toml
   [[require]]
   name = "SolveBySat"
   git = "https://github.com/LucasAllen1701/SolveBySAT.git"
   rev = "m10"
   ```

   or, in a `lakefile.lean`:

   ```
   require SolveBySat from git "https://github.com/LucasAllen1701/SolveBySAT.git" @ "m10"
   ```

3. Run `lake update SolveBySat`, then `lake build`. On the milestone 10 machine (Intel Core i5-10400) the update took
   19 s and the first build 50 s; the package took 89 MB of disk.

4. Write your goals in files of the project that start with `import SolveBySat`, for example `Mytests/Basic.lean`.
   Open them in the editor, or run `lake lean Mytests/Basic.lean`. Do not use a bare `lake env lean`: it runs the
   tactic interpreted, about 50 times slower.

To pick up a fix later, run `lake update SolveBySat` again, then `lake build`.

## What to test

Anything, from `README.md` alone. Some places to start:

- goals from your own mathematics;
- the options;
- `solve_by_sat!`;
- `(classical := true)`;
- the "Try this" suggestions;
- the messages;
- editing the file while a call runs.

## How to write a finding

One finding per heading, numbered: `## 1. …`, `## 2. …`, under **Findings** below. Each has:

- the goal and the call, as Lean code (with its `import` and anything else it needs, so that it can be run as is);
- what you expected, and what happened;
- the messages, copied;
- optionally, the machine and the time it took.

For example, the form (not a real finding):

````markdown
## 1. A short title

```lean
example … := by
  solve_by_sat [...]
```

Expected: …

Happened: …

Messages:

```
…
```
````

## Kinds

You need not sort the findings. Claude sorts each one as a bug, a confusing message or document, a limitation of the
class (stated in the guide or not), or a wish (M10_PLAN 5). Bugs and confusing messages or documents are fixed in
10d-fix, each with a regression test; a wish goes to `LATER.md` unless you want it in 1.0.0.

## Findings
