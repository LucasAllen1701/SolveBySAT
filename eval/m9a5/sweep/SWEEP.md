# 9a-5: the sweep (M9_PLAN 6.7, step 1)

| flags | specs | compiled before | compiled after | rules compared |
|---|---:|---:|---:|---:|
| `nodeBounds,exclusivePairs,rewriteTrim` | 40 | 40 | 40 | 0 |
| `nodeBounds,exclusivePairs,rewriteTrim,cases` | 40 | 40 | 40 | 0 |
| `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite` | 489 | 489 | 489 | 3636 |
| `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite,cases` | 489 | 489 | 489 | 3694 |
| `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite,cases,rewriteLiberal` | 489 | 488 | 489 | 9843 |
| `nodeBounds,exclusivePairs,iffEq,rewrite` | 400 | 400 | 400 | 4589 |
| `nodeBounds,exclusivePairs,iffEq,rewrite,cases,rewriteLiberal` | 2 | 2 | 2 | 40 |

Specs compared where compilation succeeded before: 1948; differences: 0.


Specs that failed to compile before the fix: 1.

- `main:A/List.getElem?_of_mem|nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite,cases,rewriteLiberal`: before internal_error ('solve_by_sat: internal: the compiled rule rw.Exists.congr.1@H#23 is [c:Eq(lvl:succ(lvl:zero), sort(lvl:zero), c:Exists(lvl:zero, c:LT.lt(lvl:zero, c:Nat, c:instLTNat, ?i#102, c:List.length(?u_1#99, ?α'); after ok, 28 rules

The count of liberal candidates not in the strict selection (`liberal_extra_total`, recorded by every run with rewrite) changed for 2 specs; it is a count, not a rule set.

- `main:A/List.getElem?_of_mem|nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite`: 24 → 23
- `main:A/List.getElem?_of_mem|nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite,cases`: 24 → 23
