# 9a-5: the choice of the middle variant's version (M9_PLAN 6.7, step 3)

A goal qualifies for a version if every rule (by key, the equality core included) of one of its recorded liberal proofs is among the version's rules before trimming, for that proof's spec and setting (`check`), or, failing that, if its one run with the version is proved at or below the liberal proof's N (`run`).

| goal | typed | untyped | reach |
| --- | --- | --- | --- |
| list_mem_singleton | check | check | check |
| order_ge_or_lt_of_le | check | check | check |
| A/Int.le_of_add_le_add_left | check | check | check |
| A/Int.lt_add_of_sub_left_lt | check | check | check |
| B/Option.choice_eq_some/9 | check | check | check |

**The choice: `typed`** (the narrowest version for which all 5 goals qualify).
