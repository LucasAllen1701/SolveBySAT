# 9c-2: listed induction principles and types with proof fields (M9_PLAN 6.10)

Written by `eval/m9c2/report.py` from the data files of `eval/m9c2/` and 9c's `eval/m9c/runs/` and `eval/m9c/inputs/`. The design and the argument are in NOTES.md ("9c-2").

## The first evaluation, stopped (M9_PLAN 6.11)

- A first run of step 7 stopped in group F2 after 30 of 139 goals (the pilot, and the full B3 parts, 24, 24 and 24 records): `STOP: "compile_error" on main:A/Lean.Grind.Field.zpow_add_one: "solve_by_sat: internal: the compiled rule rw.Ne.subst.2@root#5 is [c:False, …`.
- The cause: with `inductionProofFields`, the instance binder `inst : Lean.Grind.Field α` became a candidate, and its case hypotheses (from the constructor's proof fields, `≠` among them) were compiled without SPEC 4.1's preprocessing, so a rewrite rule made for an `Ne` atom did not match its compiled statement; and the driver had no name for stop 17 (it exited 1). The fix (6.11, decisions 1 to 3): case hypotheses are preprocessed, an instance gets no case analysis on its proof fields, stop 17 is named. NOTES.md, "9c-2: a stop in step 7, its cause and the fix".
- Its data is set aside and stays in git history: `eval/m9c2/runs/` at `b8e0506`, its driver log to the stop at `f248556`. Everything below is the evaluation redone from the pilot after the fix, with the same specs, settings and limits.

## The groups

- **Group B3**: the third benchmark `Test/MathBench3.lean`, 24 goals, in three settings; `inductionUsing` is each goal's listed principles.
- **Group F2**: 9c's 139 goals, unchanged; `inductionUsing` is each goal's family 2 obstacles that pass the shape test (103 goals have at least one).
- **Group B2**: 9c's inductive benchmark, 40 goals. **Group R**: 9c's 400 specs.
- Limits: solver 20 s per call, N loop 120 s, watchdog 300 s, N from 1 to 10, memory cap 10 GB; node bounds, exclusive pairs and `rewriteTrim` on.
- Stops: 0.

## Outcomes per group and setting

| part | setting | runs | proved | no_proof_le_Nmax | timeout | crash |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| B3_off | every milestone 9 option off | 24 | 0 | 24 | 0 | 0 |
| B3_ind | induction, inductionUsing, inductionProofFields | 24 | 22 | 2 | 0 | 0 |
| B3_rwci | iffEq, rewrite, cases, induction, inductionUsing, inductionProofFields | 24 | 24 | 0 | 0 | 0 |
| F2 | 9c's (iffEq, rewrite, cases, induction) with inductionUsing, inductionProofFields | 139 | 0 | 32 | 100 | 7 |
| B2 | 9c's B2_rwci (iffEq, rewrite, cases, induction) with inductionProofFields | 40 | 37 | 0 | 3 | 0 |
| R | 9c's (iffEq, rewrite, cases, induction) with inductionProofFields | 400 | 190 | 21 | 185 | 4 |

## Proved at N

| part | N = 1 | N = 2 | N = 3 | N = 4 | N = 5 | N = 6 | N = 7 | N = 8 | N = 9 | N = 10 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| B3_off | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| B3_ind | 0 | 0 | 4 | 4 | 9 | 3 | 1 | 1 | 0 | 0 |
| B3_rwci | 0 | 0 | 4 | 4 | 10 | 3 | 2 | 1 | 0 | 0 |
| F2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| B2 | 0 | 1 | 2 | 10 | 9 | 8 | 4 | 1 | 2 | 0 |
| R | 53 | 42 | 33 | 27 | 19 | 11 | 3 | 2 | 0 | 0 |

## Rules used by the proofs, by kind

Nodes of the decoded proofs, summed over the proved runs. An induction rule is *listed* when its principle is in the goal's `inductionUsing`, and *default* (9c's rule) otherwise. Case hypotheses: those from a principle's minor premises and from proof fields.

| part | proved | default rules | listed rules | proofs with a listed rule | induction hypotheses | case hypotheses | Or.elim | Exists.elim | False.elim | subst | congr | refl | symm | trans | proofs with a generated rule | propext nodes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| B3_off | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| B3_ind | 22 | 15 | 8 | 8 | 16 | 12 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| B3_rwci | 24 | 16 | 9 | 9 | 17 | 13 | 1 | 0 | 0 | 1 | 0 | 0 | 1 | 0 | 1 | 0 |
| F2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| B2 | 37 | 36 | 0 | 0 | 26 | 0 | 0 | 0 | 3 | 3 | 4 | 0 | 2 | 3 | 6 | 0 |
| R | 190 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 10 | 90 | 3 | 6 | 9 | 79 | 19 |

The listed principles used, by name (nodes):

| part | principle | nodes |
| --- | --- | ---: |
| B3_ind | `Fin.induction` | 1 |
| B3_ind | `Nat.caseStrongRecOn` | 1 |
| B3_ind | `Nat.strongRecOn` | 6 |
| B3_rwci | `Fin.induction` | 1 |
| B3_rwci | `Nat.caseStrongRecOn` | 1 |
| B3_rwci | `Nat.strongRecOn` | 7 |

Induction rules made (compilations that recorded them), listed rules left out as covered, and case hypotheses made:

| part | runs with a rule | rules made | listed rules left out (covered) | induction hypotheses made | case hypotheses made |
| --- | ---: | ---: | ---: | ---: | ---: |
| B3_off | 0 | 0 | 0 | 0 | 0 |
| B3_ind | 24 | 61 | 0 | 42 | 11 |
| B3_rwci | 24 | 61 | 0 | 42 | 11 |
| F2 | 130 | 273 | 104 | 125 | 46 |
| B2 | 40 | 52 | 0 | 51 | 0 |
| R | 374 | 897 | 0 | 562 | 151 |

Listed rules left out, by principle and the rule that covers them:

| part | listed principle | covered by | rules |
| --- | --- | --- | ---: |
| F2 | `Array.casesOn` | `Array.casesOn` | 29 |
| F2 | `Bool.casesOn` | `Bool.casesOn` | 5 |
| F2 | `Fin.casesOn` | `Fin.casesOn` | 3 |
| F2 | `Lean.Omega.LinearCombo.casesOn` | `Lean.Omega.LinearCombo.casesOn` | 1 |
| F2 | `List.casesOn` | `List.rec` | 2 |
| F2 | `List.rec` | `List.rec` | 8 |
| F2 | `Option.casesOn` | `Option.casesOn` | 10 |
| F2 | `Prod.casesOn` | `Prod.casesOn` | 3 |
| F2 | `Rat.numDenCasesOn''` | `Rat.casesOn` | 2 |
| F2 | `Std.ExtDHashMap.inductionOn` | `Std.ExtDHashMap.inductionOn` | 7 |
| F2 | `Std.ExtDTreeMap.inductionOn` | `Std.ExtDTreeMap.inductionOn` | 12 |
| F2 | `String.Slice.Pattern.SearchStep.casesOn` | `String.Slice.Pattern.SearchStep.casesOn` | 1 |
| F2 | `USize.casesOn` | `USize.casesOn` | 2 |
| F2 | `Vector.casesOn` | `Vector.casesOn` | 18 |
| F2 | `_private.Init.Grind.Ring.Field.0.Lean.Grind.Field.zpow_add_one.match_1_1` | `Int.casesOn` | 1 |

## The benchmark B3, goal by goal

Label, listed principles and hand count: from `eval/m9c2/bench3.jsonl` (written with the benchmark, before any 9c-2 code).

| goal | area | label | listed | hand count | B3_off | B3_ind | B3_rwci |
| --- | --- | --- | --- | ---: | --- | --- | --- |
| `strong_basic` | strong induction | induction | `Nat.strongRecOn` | 4 | no proof ≤ 10 | proved N = 4 | proved N = 4 |
| `strong_fun` | strong induction | induction | `Nat.strongRecOn` | 5 | no proof ≤ 10 | proved N = 5 | proved N = 5 |
| `strong_half` | strong induction | induction | `Nat.strongRecOn` | 6 | no proof ≤ 10 | proved N = 6 | proved N = 6 |
| `strong_gen` | strong induction | induction | `Nat.strongRecOn` | 4 | no proof ≤ 10 | proved N = 4 | proved N = 4 |
| `strong_two_funs` | strong induction | induction | `Nat.strongRecOn` | 8 | no proof ≤ 10 | proved N = 8 | proved N = 8 |
| `strong_mutual` | strong induction | induction | `Nat.strongRecOn` | 5 | no proof ≤ 10 | proved N = 5 | proved N = 5 |
| `strong_cases` | strong induction | induction+cases | `Nat.strongRecOn` | 8 | no proof ≤ 10 | no proof ≤ 10 | proved N = 7 |
| `strong_case_succ` | strong induction | induction | `Nat.caseStrongRecOn` | 5 | no proof ≤ 10 | proved N = 5 | proved N = 5 |
| `two_step` | listed principles | induction | `NatInd.twoStep` | 6 | no proof ≤ 10 | proved N = 6 | proved N = 6 |
| `two_step_alt` | listed principles | induction | `NatInd.twoStep` | 6 | no proof ≤ 10 | proved N = 6 | proved N = 6 |
| `parity_basic` | listed principles | induction | `NatInd.parity` | 5 | no proof ≤ 10 | proved N = 5 | proved N = 5 |
| `parity_gen` | listed principles | induction | `NatInd.parity` | 5 | no proof ≤ 10 | proved N = 5 | proved N = 5 |
| `pos_ind` | listed principles | induction | `NatInd.posInd` | 5 | no proof ≤ 10 | proved N = 5 | proved N = 5 |
| `bag_induct` | listed principles | induction | `Bag.induct` | 4 | no proof ≤ 10 | proved N = 4 | proved N = 4 |
| `bag_of_list` | listed principles | induction | `Bag.inductionOn` | 3 | no proof ≤ 10 | proved N = 3 | proved N = 3 |
| `fin_induction` | listed principles | induction | `Fin.induction` | 4 | no proof ≤ 10 | proved N = 4 | proved N = 4 |
| `fin_mk` | proof fields | induction | – | 3 | no proof ≤ 10 | proved N = 3 | proved N = 3 |
| `fin_le` | proof fields | induction | – | 5 | no proof ≤ 10 | proved N = 5 | proved N = 5 |
| `fin_two` | proof fields | induction | – | 5 | no proof ≤ 10 | proved N = 5 | proved N = 5 |
| `fin_widen` | proof fields | induction | – | 7 | no proof ≤ 10 | proved N = 7 | proved N = 7 |
| `subtype_mk` | proof fields | induction | – | 3 | no proof ≤ 10 | proved N = 3 | proved N = 3 |
| `subtype_weaken` | proof fields | induction | – | 5 | no proof ≤ 10 | proved N = 5 | proved N = 5 |
| `vector_size` | proof fields | induction | – | 3 | no proof ≤ 10 | proved N = 3 | proved N = 3 |
| `vector_rewrite` | proof fields | induction+rewrite | – | 5 | no proof ≤ 10 | no proof ≤ 10 | proved N = 5 |

Proved, by area:

| area | goals | B3_off | B3_ind | B3_rwci |
| --- | ---: | ---: | ---: | ---: |
| listed principles | 8 | 0 | 8 | 8 |
| proof fields | 8 | 0 | 7 | 8 |
| strong induction | 8 | 0 | 7 | 8 |

Proofs against the hand count (proved runs only): the found N below, at or above the hand count.

| part | below | at | above |
| --- | ---: | ---: | ---: |
| B3_off | 0 | 0 | 0 |
| B3_ind | 0 | 22 | 0 |
| B3_rwci | 1 | 23 | 0 |

## The principles, accepted and rejected by the shape test

**Group B3**: 8 principles listed; every one accepted (no run recorded a rejection).

**Group F2's family 2 obstacles** (`shapetest_F2.tsv`): 54, of which 28 accepted and 26 rejected. Goals: the F2 goals that have the obstacle.

| obstacle | goals | verdict | type of the motive's domain, or the reason |
| --- | ---: | --- | --- |
| `Array.casesOn` | 22 | accepted | Array |
| `Bool.casesOn` | 5 | accepted | Bool |
| `Bool.rec` | 2 | accepted | Bool |
| `Break.runK.match_1` | 1 | accepted | Option |
| `Fin.casesOn` | 3 | accepted | Fin |
| `Lean.Grind.AC.Seq.rec` | 1 | accepted | Lean.Grind.AC.Seq |
| `Lean.Omega.LinearCombo.casesOn` | 1 | accepted | Lean.Omega.LinearCombo |
| `List.casesOn` | 2 | accepted | List |
| `List.rec` | 1 | accepted | List |
| `Option.casesOn` | 10 | accepted | Option |
| `Prod.casesOn` | 2 | accepted | Prod |
| `Rat.numDenCasesOn'` | 1 | accepted | Rat |
| `Rat.numDenCasesOn''` | 1 | accepted | Rat |
| `Std.DHashMap.Internal.Raw.foldRev_cons_mk.match_1` | 1 | accepted | Sigma |
| `Std.DTreeMap.Internal.Impl.insert.match_3` | 2 | accepted | Ordering |
| `Std.ExtDHashMap.inductionOn` | 8 | accepted | Std.ExtDHashMap |
| `Std.ExtDTreeMap.inductionOn` | 13 | accepted | Std.ExtDTreeMap |
| `Std.IterM.stepAsHetT_filterMapWithPostcondition.match_1` | 1 | accepted | Option |
| `Std.IterM.stepAsHetT_filterMapWithPostcondition.match_3` | 1 | accepted | Std.IterStep |
| `Std.Rxc.Iterator.toList_eq_match.match_1` | 4 | accepted | Option |
| `String.Slice.Pattern.SearchStep.casesOn` | 1 | accepted | String.Slice.Pattern.SearchStep |
| `UInt8.casesOn` | 1 | accepted | UInt8 |
| `USize.casesOn` | 1 | accepted | USize |
| `Vector.casesOn` | 14 | accepted | Vector |
| `_private.Init.Data.Fin.Lemmas.0.Fin.add_one_lt_iff.match_1_3` | 1 | accepted | Fin |
| `_private.Init.Data.Int.Order.0.Int.sign_pos_iff.match_1_1` | 1 | accepted | Int |
| `_private.Init.Grind.Ring.Field.0.Lean.Grind.Field.zpow_add_one.match_1_1` | 1 | accepted | Int |
| `_private.Std.Data.Internal.List.Associative.0.Std.Internal.List.Option.any_dmap.match_1` | 3 | accepted | Subtype |
| `BitVec.sdiv_eq.match_1` | 1 | rejected | the motive takes 2 arguments, not one |
| `ByteArray.IsValidUTF8.casesOn` | 1 | rejected | the motive's domain b.IsValidUTF8 is a proposition |
| `Lean.Grind.AC.Seq.erase0.induct_unfolding` | 1 | rejected | the motive takes 2 arguments, not one |
| `Lean.Grind.CommRing.Poly.mulMon_nc.go.induct_unfolding` | 1 | rejected | the motive takes 3 arguments, not one |
| `List.Perm.rec` | 1 | rejected | the motive takes 3 arguments, not one |
| `List.brecOn` | 5 | rejected | minor F_1: an induction hypothesis does not conclude `motive t` |
| `Nat.brecOn` | 2 | rejected | minor F_1: an induction hypothesis does not conclude `motive t` |
| `Std.ExtDHashMap.inductionOn₂` | 1 | rejected | the motive takes 2 arguments, not one |
| `Std.ExtDTreeMap.inductionOn₂` | 2 | rejected | the motive takes 2 arguments, not one |
| `Std.ExtTreeMap.minEntry.match_1` | 4 | rejected | the motive takes 3 arguments, not one |
| `String.Slice.Pattern.Model.IsLongestMatchAtChain.rec` | 2 | rejected | the motive takes 3 arguments, not one |
| `Sum.instBEq.beq.match_1` | 2 | rejected | the motive takes 2 arguments, not one |
| `WellFounded.induction` | 1 | rejected | the motive's domain α is not a constant applied to arguments |
| `_private.Init.Data.Int.DivMod.Bootstrap.0.Int.neg_ediv_of_dvd.match_1_1` | 1 | rejected | the motive takes 3 arguments, not one |
| `_private.Init.Data.Int.DivMod.Bootstrap.0.Int.ofNat_dvd.match_1_7` | 1 | rejected | the motive takes 4 arguments, not one |
| `_private.Init.Data.Int.DivMod.Lemmas.0.Int.ediv_neg_of_neg_of_pos.match_1_1` | 1 | rejected | the motive takes 6 arguments, not one |
| `_private.Init.Data.Int.DivMod.Lemmas.0.Int.toNat_emod.match_1_1` | 1 | rejected | the motive takes 6 arguments, not one |
| `_private.Init.Data.Int.Order.0.Int.mem_toNat?.match_1_1` | 1 | rejected | the motive takes 2 arguments, not one |
| `_private.Init.Data.Int.Order.0.Int.sign_eq_one_of_pos.match_1_1` | 1 | rejected | the motive takes 3 arguments, not one |
| `_private.Init.Data.List.Lemmas.0.List.mem_of_head?.match_1_1` | 1 | rejected | the motive takes 3 arguments, not one |
| `_private.Init.Data.Option.Instances.0.Option.eq_of_eq_some.match_1_1` | 1 | rejected | the motive takes 3 arguments, not one |
| `_private.Init.Data.Option.Lemmas.0.Option.merge_eq_or_eq.match_1_1` | 1 | rejected | the motive takes 2 arguments, not one |
| `_private.Init.Omega.IntList.0.List.getElem?_zipWithAll.match_1` | 4 | rejected | the motive takes 2 arguments, not one |
| `_private.Std.Data.DTreeMap.Lemmas.0.Std.DTreeMap.Equiv.symm.match_1_1` | 1 | rejected | the motive's domain t₁.Equiv t₂ is a proposition |
| `_private.Std.Data.HashSet.Lemmas.0.Std.HashSet.Equiv.trans.match_1_1` | 1 | rejected | the motive takes 2 arguments, not one |
| `_private.Std.Data.TreeSet.Raw.Lemmas.0.Std.TreeSet.Raw.Equiv.symm.match_1_1` | 1 | rejected | the motive's domain t₁.Equiv t₂ is a proposition |

Rejections by reason:

| reason | obstacles |
| --- | ---: |
| the motive takes 2 arguments, not one | 9 |
| the motive takes 3 arguments, not one | 8 |
| minor F_1: an induction hypothesis does not conclude `motive t` | 2 |
| the motive takes 6 arguments, not one | 2 |
| the motive's domain t₁.Equiv t₂ is a proposition | 2 |
| the motive takes 4 arguments, not one | 1 |
| the motive's domain b.IsValidUTF8 is a proposition | 1 |
| the motive's domain α is not a constant applied to arguments | 1 |

## Clauses added per family (countOnly, N = 5)

Pooled over the specs of each group measured in both settings (status ok in both): 9c's setting (`rwtrimcasesind`: iffEq, rewrite, rewriteTrim, cases, induction) and 9c-2's (`rwtrimcasesindpf`: the same with inductionProofFields, and each spec's `using` as inductionUsing).

**Group R**: 400 of 400 specs measured in both settings; 322 with the same number of clauses in both.

| family | 9c | 9c-2 | added | ratio |
| --- | ---: | ---: | ---: | ---: |
| 1 node assignment | 191,557 | 194,848 | 3,291 | 1.017 |
| 2 tree shape | 230,710 | 236,683 | 5,973 | 1.026 |
| 3 context (local hypotheses, ancestors) | 117,042 | 119,817 | 2,775 | 1.024 |
| 4 matching | 33,496,823 | 33,785,482 | 288,659 | 1.009 |
| 5 decomposition | 2,609,494,581 | 2,641,297,142 | 31,802,561 | 1.012 |
| 6 links (environment copies) | 9,589,730 | 9,731,580 | 141,850 | 1.015 |
| 7 eigenvariables, occurs check, scope | 14,301,908 | 14,577,871 | 275,963 | 1.019 |
| 8 groundness | 617,425,772 | 625,264,652 | 7,838,880 | 1.013 |
| 10 symmetry breaking | 15,968 | 15,986 | 18 | 1.001 |
| 11 node bounds | 29,980 | 31,034 | 1,054 | 1.035 |
| 12 cases (case children, resume) | 62,051 | 69,350 | 7,299 | 1.118 |
| 13 cases (case and resume links) | 4,996,760 | 5,630,626 | 633,866 | 1.127 |
| 14 induction (re-entry, substituted slots) | 519,738 | 566,573 | 46,835 | 1.090 |
| **total** | 3,290,472,620 | 3,331,521,644 | 41,049,024 | 1.012 |

Per spec, clauses in 9c-2's setting over 9c's: median 1.000, from 1.000 to 2.702.

**Group F2**: 139 of 139 specs measured in both settings; 112 with the same number of clauses in both.

| family | 9c | 9c-2 | added | ratio |
| --- | ---: | ---: | ---: | ---: |
| 1 node assignment | 68,001 | 69,908 | 1,907 | 1.028 |
| 2 tree shape | 91,576 | 94,700 | 3,124 | 1.034 |
| 3 context (local hypotheses, ancestors) | 42,958 | 44,247 | 1,289 | 1.030 |
| 4 matching | 12,196,237 | 12,406,132 | 209,895 | 1.017 |
| 5 decomposition | 1,775,166,189 | 1,808,289,261 | 33,123,072 | 1.019 |
| 6 links (environment copies) | 4,234,844 | 4,313,912 | 79,068 | 1.019 |
| 7 eigenvariables, occurs check, scope | 8,443,162 | 8,537,746 | 94,584 | 1.011 |
| 8 groundness | 336,173,889 | 338,892,025 | 2,718,136 | 1.008 |
| 10 symmetry breaking | 8,990 | 9,044 | 54 | 1.006 |
| 11 node bounds | 10,451 | 10,651 | 200 | 1.019 |
| 12 cases (case children, resume) | 20,950 | 22,408 | 1,458 | 1.070 |
| 13 cases (case and resume links) | 2,043,164 | 2,106,108 | 62,944 | 1.031 |
| 14 induction (re-entry, substituted slots) | 141,493 | 156,801 | 15,308 | 1.108 |
| **total** | 2,138,641,904 | 2,174,952,943 | 36,311,039 | 1.017 |

Per spec, clauses in 9c-2's setting over 9c's: median 1.000, from 1.000 to 80546.000.

## Group B2 against 9c's B2_rwci

| comparison | runs |
| --- | ---: |
| not proved in either, same outcome, ending at a lower N | 1 |
| not proved in either, same outcome, ending at the same N | 2 |
| proved in both, at the same N | 37 |

## Group R against 9c's R

| comparison | runs |
| --- | ---: |
| not proved in either, outcome changed, ending at a higher N | 2 |
| not proved in either, outcome changed, ending at the same N | 1 |
| not proved in either, same outcome, ending at a higher N | 8 |
| not proved in either, same outcome, ending at a lower N | 28 |
| not proved in either, same outcome, ending at the same N | 170 |
| proved in 9c, now timeout | 1 |
| proved in both, at the same N | 190 |

The runs whose proof changed:

- `main:B/Std.ExtDTreeMap.Const.size_insertMany_list_le/5`: proved at N = 3 in 9c, now timeout at N = 3

## Group F2 against 9c's F2

| comparison | runs |
| --- | ---: |
| not proved in either, outcome changed, ending at a higher N | 2 |
| not proved in either, outcome changed, ending at a lower N | 6 |
| not proved in either, outcome changed, ending at the same N | 4 |
| not proved in either, same outcome, ending at a higher N | 7 |
| not proved in either, same outcome, ending at a lower N | 5 |
| not proved in either, same outcome, ending at the same N | 115 |

## Group F2: the proved goals

No goal of group F2 was proved.

