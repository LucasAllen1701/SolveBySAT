# eval/m9c2: status of stage 9c-2 (M9_PLAN 6.10)

Updated 2026-12-05 05:40:35.

- B3_off: 24 of 24 results: no_proof_le_Nmax 24
- B3_ind: 24 of 24 results: no_proof_le_Nmax 2, proved 22
- B3_rwci: 24 of 24 results: proved 24
- F2: 30 of 139 results: compile_error 1, crash/oom 1, no_proof_le_Nmax 6, timeout 22
  - stops: main:A/Lean.Grind.Field.zpow_add_one: an internal error (M9_PLAN 6.10): solve_by_sat: internal: the compiled rule rw.Ne.subst.2@root#5 is [c:False,
 c:Eq(lvl:succ(lvl:param:u_1), ?α#0, ?a#77, ?b#78),
 c:False,
 c:Eq(lvl:succ(lvl:param:u_1), ?α#0, ?x0#79, ?a#77)] (local to
- B2: 5 of 40 results: proved 5
- R: 5 of 400 results: no_proof_le_Nmax 1, proved 2, timeout 2
