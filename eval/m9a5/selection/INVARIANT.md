# 9a-5: the invariant (M9_PLAN 6.7, step 3)

strict ⊆ `typed` ⊆ `untyped` ⊆ `reach` ⊆ liberal (fixed), by key, before trimming, for every spec of groups B, F and R in each of its settings with rewrite (9b), and lib_named's two specs; on the keys selected (substitution and congruence) and on the keys of the rules built (the equality core included).

| group | flags | specs | compiled (all five) | violations (selected) | violations (built) |
| --- | --- | ---: | ---: | ---: | ---: |
| B | `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite` | 40 | 40 | 0 | 0 |
| B | `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite,cases` | 40 | 40 | 0 | 0 |
| F | `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite` | 49 | 49 | 0 | 0 |
| F | `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite,cases` | 49 | 49 | 0 | 0 |
| R | `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite` | 400 | 400 | 0 | 0 |
| R | `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite,cases` | 400 | 400 | 0 | 0 |
| named | `nodeBounds,exclusivePairs,iffEq,rewrite,cases` | 2 | 2 | 0 | 0 |

Internal errors: 0. Violations and other failures: 0.

