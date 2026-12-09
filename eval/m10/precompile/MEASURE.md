# 10a-2: the encoding interpreted against compiled (M10_PLAN 7.1, step 4)

Written by `eval/m10/precompile/report.py` from `measure_interpreted.jsonl` (`lake env lean`) and
`measure_compiled.jsonl` (`lake lean`, the library precompiled), both from `Measure.lean`. Times in ms, heartbeats
in thousands (the unit of `maxHeartbeats`); the encoding includes the DIMACS text, as in the call. `same`: the
DIMACS text has the same hash both ways. A dash: not encoded (R1's early exit, or an earlier N over 120 s).

## Summary

| goal | proof at N | N = 10 enc. ms interp. / comp. | N = 10 hb interp. / comp. | reach (200000 hb) interp. / comp. | reach (60 s) interp. / comp. |
|---|---|---|---|---|---|
| M2 le_trans | 5 | 1809 / 36 | 25128 / 654 | 10 / 10 | 10 / 10 |
| M9 not_le | 1 | 15163 / 307 | 210617 / 5668 | 6 / 10 | 10 / 10 |
| M9 rewrite_trans | 4 | 18716 / 384 | 257398 / 6711 | 6 / 10 | 9 / 10 |
| M9 m9b_nested | 9 | 13159 / 107 | 74175 / 1864 | 9 / 10 | 10 / 10 |
| M10Heartbeats trichotomy | 7 | — / 14693 | — / 270704 | 2 / 6 | 4 / 7 |
| bench order_le_or_lt | 5 | 7752 / 156 | 107803 / 2899 | 8 / 10 | 10 / 10 |
| bench set_nonempty_mono | 4 | 10459 / 215 | 149276 / 3934 | 7 / 10 | 10 / 10 |
| bench2 gen_shift | 4 | 6949 / 142 | 95263 / 2575 | 8 / 10 | 10 / 10 |
| bench3 strong_basic | 4 | 4542 / 94 | 64761 / 1673 | 9 / 10 | 10 / 10 |
| bench4 split_basic | 6 | 1522 / 31 | 21950 / 542 | 10 / 10 | 10 / 10 |

DIMACS text the same interpreted and compiled: yes, on 96 CNFs encoded both ways.

## Per goal and N

### M2 le_trans

compile: interpreted 4 ms, 32 hb; compiled 0 ms, 4 hb

| N | clauses | enc. ms interp. | enc. ms comp. | ratio | hb interp. | hb comp. | ratio | same | answer | solve ms |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 274 | 9 | 0 | 9× | 125 | 4 | 31.2× | yes | unsat | 13 |
| 2 | 984 | 30 | 0 | 30× | 401 | 12 | 33.4× | yes | unsat | 13 |
| 3 | 3310 | 92 | 2 | 46× | 1252 | 35 | 35.8× | yes | unsat | 12 |
| 4 | 6944 | 186 | 4 | 46× | 2557 | 69 | 37.1× | yes | unsat | 21 |
| 5 | 12103 | 318 | 6 | 53× | 4388 | 118 | 37.2× | yes | sat | 22 |
| 6 | 19001 | 488 | 9 | 54× | 6822 | 181 | 37.7× | yes | sat | 22 |
| 7 | 29493 | 746 | 15 | 50× | 10498 | 276 | 38.0× | yes | sat | 23 |
| 8 | 41017 | 1036 | 21 | 49× | 14524 | 380 | 38.2× | yes | sat | 40 |
| 9 | 54981 | 1386 | 28 | 50× | 19372 | 506 | 38.3× | yes | sat | 40 |
| 10 | 71597 | 1809 | 36 | 50× | 25128 | 654 | 38.4× | yes | sat | 41 |

### M9 not_le

compile: interpreted 11 ms, 98 hb; compiled 1 ms, 16 hb

| N | clauses | enc. ms interp. | enc. ms comp. | ratio | hb interp. | hb comp. | ratio | same | answer | solve ms |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 1330 | 40 | 1 | 40× | 524 | 20 | 26.2× | yes | sat | 13 |
| 2 | 7711 | 206 | 4 | 52× | 2736 | 84 | 32.6× | yes | sat | 22 |
| 3 | 28447 | 724 | 15 | 48× | 9680 | 278 | 34.8× | yes | sat | 23 |
| 4 | 60665 | 1507 | 32 | 47× | 20442 | 574 | 35.6× | yes | sat | 43 |
| 5 | 111982 | 2745 | 57 | 48× | 37461 | 1036 | 36.2× | yes | sat | 80 |
| 6 | 183337 | 4464 | 95 | 47× | 61061 | 1671 | 36.5× | yes | sat | 84 |
| 7 | 266629 | 6505 | 132 | 49× | 88466 | 2411 | 36.7× | yes | sat | 147 |
| 8 | 368955 | 8833 | 181 | 49× | 122063 | 3315 | 36.8× | yes | sat | 147 |
| 9 | 491895 | 11714 | 239 | 49× | 162966 | 4396 | 37.1× | yes | sat | 211 |
| 10 | 637029 | 15163 | 307 | 49× | 210617 | 5668 | 37.2× | yes | sat | 217 |

### M9 rewrite_trans

compile: interpreted 11 ms, 99 hb; compiled 2 ms, 24 hb

| N | clauses | enc. ms interp. | enc. ms comp. | ratio | hb interp. | hb comp. | ratio | same | answer | solve ms |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 535 | 19 | 0 | 19× | 245 | 11 | 22.3× | yes | unsat | 13 |
| 2 | 8200 | 226 | 4 | 56× | 3038 | 86 | 35.3× | yes | unsat | 21 |
| 3 | 28949 | 769 | 18 | 43× | 10412 | 283 | 36.8× | yes | unsat | 38 |
| 4 | 72493 | 1879 | 44 | 43× | 25762 | 685 | 37.6× | yes | sat | 43 |
| 5 | 127294 | 3264 | 67 | 49× | 44851 | 1186 | 37.8× | yes | sat | 78 |
| 6 | 198990 | 5066 | 105 | 48× | 69629 | 1837 | 37.9× | yes | sat | 139 |
| 7 | 303073 | 7704 | 160 | 48× | 105384 | 2767 | 38.1× | yes | sat | 191 |
| 8 | 436609 | 11017 | 223 | 49× | 151046 | 3953 | 38.2× | yes | sat | 299 |
| 9 | 579581 | 14570 | 292 | 50× | 200217 | 5223 | 38.3× | yes | sat | 357 |
| 10 | 747674 | 18716 | 384 | 49× | 257398 | 6711 | 38.4× | yes | sat | 376 |

### M9 m9b_nested

compile: interpreted 3 ms, 24 hb; compiled 0 ms, 3 hb

| N | clauses | enc. ms interp. | enc. ms comp. | ratio | hb interp. | hb comp. | ratio | same | answer | solve ms |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 205 | 7 | 0 | 7× | 91 | 4 | 22.8× | yes | unsat | 14 |
| 2 | 1977 | 56 | 1 | 56× | 744 | 22 | 33.8× | yes | unsat | 14 |
| 3 | 7337 | 200 | 4 | 50× | 2749 | 74 | 37.1× | yes | unsat | 22 |
| 4 | 17151 | 453 | 9 | 50× | 6383 | 167 | 38.2× | yes | unsat | 22 |
| 5 | 32228 | 850 | 17 | 50× | 11950 | 308 | 38.8× | yes | unsat | 38 |
| 6 | 50966 | 1341 | 29 | 46× | 18860 | 484 | 39.0× | yes | unsat | 37 |
| 7 | 74996 | 1939 | 41 | 47× | 27706 | 707 | 39.2× | yes | unsat | 69 |
| 8 | 110136 | 2869 | 62 | 46× | 40582 | 1031 | 39.4× | yes | unsat | 70 |
| 9 | 147843 | 3825 | 80 | 48× | 54399 | 1379 | 39.4× | yes | sat | 132 |
| 10 | 200814 | 13159 | 107 | 123× | 74175 | 1864 | 39.8× | yes | sat | 136 |

### M10Heartbeats trichotomy

compile: interpreted 60 ms, 607 hb; compiled 8 ms, 90 hb

| N | clauses | enc. ms interp. | enc. ms comp. | ratio | hb interp. | hb comp. | ratio | same | answer | solve ms |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 5942 | 192 | 4 | 48× | 2469 | 102 | 24.2× | yes | unsat | 21 |
| 2 | 85760 | 2238 | 47 | 48× | 30103 | 879 | 34.2× | yes | unsat | 70 |
| 3 | 504471 | 12698 | 263 | 48× | 172742 | 4809 | 35.9× | yes | unsat | 223 |
| 4 | 1596425 | 39650 | 809 | 49× | 542516 | 14907 | 36.4× | yes | unsat | 782 |
| 5 | 3598397 | 86587 | 1821 | 48× | 1217444 | 33276 | 36.6× | yes | unsat | 1998 |
| 6 | 6390798 | 155186 | 3241 | 48× | 2177506 | 58834 | 37.0× | yes | unsat | 2518 |
| 7 | 10526747 | — | 5240 | — | — | 96333 | — |  | sat | 9084 |
| 8 | 15468514 | — | 7656 | — | — | 141153 | — |  | sat | 45570 |
| 9 | 22311842 | — | 11020 | — | — | 202709 | — |  | sat | 37064 |
| 10 | 29859912 | — | 14693 | — | — | 270704 | — |  | timeout | 60146 |

### bench order_le_or_lt

compile: interpreted 5 ms, 43 hb; compiled 0 ms, 5 hb

| N | clauses | enc. ms interp. | enc. ms comp. | ratio | hb interp. | hb comp. | ratio | same | answer | solve ms |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 394 | 12 | 0 | 12× | 164 | 7 | 23.4× | yes | unsat | 24 |
| 2 | 3760 | 105 | 2 | 52× | 1378 | 43 | 32.0× | yes | unsat | 23 |
| 3 | 11694 | 314 | 7 | 45× | 4201 | 123 | 34.2× | yes | unsat | 23 |
| 4 | 28114 | 733 | 15 | 49× | 9967 | 282 | 35.3× | yes | unsat | 23 |
| 5 | 49489 | 1274 | 26 | 49× | 17461 | 488 | 35.8× | yes | sat | 45 |
| 6 | 78266 | 1996 | 40 | 50× | 27516 | 763 | 36.1× | yes | sat | 80 |
| 7 | 120638 | 3044 | 66 | 46× | 42230 | 1160 | 36.4× | yes | sat | 135 |
| 8 | 176241 | 4438 | 91 | 49× | 61493 | 1678 | 36.6× | yes | sat | 142 |
| 9 | 236365 | 5987 | 121 | 49× | 82976 | 2238 | 37.1× | yes | sat | 198 |
| 10 | 307672 | 7752 | 156 | 50× | 107803 | 2899 | 37.2× | yes | sat | 267 |

### bench set_nonempty_mono

compile: interpreted 3 ms, 22 hb; compiled 0 ms, 3 hb

| N | clauses | enc. ms interp. | enc. ms comp. | ratio | hb interp. | hb comp. | ratio | same | answer | solve ms |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 669 | 20 | 0 | 20× | 269 | 9 | 29.9× | yes | unsat | 13 |
| 2 | 5686 | 151 | 3 | 50× | 2046 | 59 | 34.7× | yes | unsat | 21 |
| 3 | 17518 | 446 | 9 | 50× | 6177 | 172 | 35.9× | yes | unsat | 22 |
| 4 | 39127 | 988 | 20 | 49× | 13654 | 373 | 36.6× | yes | sat | 42 |
| 5 | 71877 | 1758 | 37 | 48× | 24942 | 674 | 37.0× | yes | sat | 78 |
| 6 | 112908 | 2746 | 58 | 47× | 39046 | 1050 | 37.2× | yes | sat | 140 |
| 7 | 165269 | 4020 | 92 | 44× | 57013 | 1528 | 37.3× | yes | sat | 139 |
| 8 | 239914 | 5827 | 120 | 49× | 83262 | 2204 | 37.8× | yes | sat | 199 |
| 9 | 333123 | 8082 | 170 | 48× | 115314 | 3043 | 37.9× | yes | sat | 262 |
| 10 | 431946 | 10459 | 215 | 49× | 149276 | 3934 | 37.9× | yes | sat | 271 |

### bench2 gen_shift

compile: interpreted 7 ms, 64 hb; compiled 1 ms, 12 hb

| N | clauses | enc. ms interp. | enc. ms comp. | ratio | hb interp. | hb comp. | ratio | same | answer | solve ms |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 257 | 10 | 0 | 10× | 127 | 6 | 21.2× | yes | unsat | 13 |
| 2 | 3909 | 109 | 2 | 54× | 1426 | 44 | 32.4× | yes | unsat | 13 |
| 3 | 12288 | 323 | 7 | 46× | 4366 | 126 | 34.7× | yes | unsat | 21 |
| 4 | 25283 | 663 | 14 | 47× | 8906 | 253 | 35.2× | yes | sat | 24 |
| 5 | 46279 | 1182 | 25 | 47× | 16206 | 454 | 35.7× | yes | sat | 41 |
| 6 | 72203 | 1836 | 38 | 48× | 25193 | 700 | 36.0× | yes | sat | 43 |
| 7 | 110019 | 2780 | 57 | 49× | 38255 | 1052 | 36.4× | yes | sat | 79 |
| 8 | 152442 | 3849 | 78 | 49× | 52885 | 1448 | 36.5× | yes | sat | 82 |
| 9 | 203569 | 5134 | 105 | 49× | 70479 | 1922 | 36.7× | yes | sat | 137 |
| 10 | 274649 | 6949 | 142 | 49× | 95263 | 2575 | 37.0× | yes | sat | 193 |

### bench3 strong_basic

compile: interpreted 7 ms, 61 hb; compiled 1 ms, 18 hb

| N | clauses | enc. ms interp. | enc. ms comp. | ratio | hb interp. | hb comp. | ratio | same | answer | solve ms |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 54 | 5 | 0 | 5× | 53 | 4 | 13.2× | yes | unsat | 13 |
| 2 | 954 | 31 | 0 | 31× | 389 | 14 | 27.8× | yes | unsat | 13 |
| 3 | 4502 | 126 | 3 | 42× | 1682 | 50 | 33.6× | yes | unsat | 21 |
| 4 | 11184 | 303 | 7 | 43× | 4130 | 116 | 35.6× | yes | sat | 22 |
| 5 | 24377 | 630 | 14 | 45× | 8904 | 242 | 36.8× | yes | sat | 23 |
| 6 | 41883 | 1074 | 23 | 47× | 15229 | 406 | 37.5× | yes | sat | 41 |
| 7 | 67890 | 1727 | 36 | 48× | 24595 | 646 | 38.1× | yes | sat | 42 |
| 8 | 98171 | 2498 | 53 | 47× | 35477 | 926 | 38.3× | yes | sat | 76 |
| 9 | 135286 | 3439 | 70 | 49× | 48804 | 1266 | 38.5× | yes | sat | 78 |
| 10 | 179795 | 4542 | 94 | 48× | 64761 | 1673 | 38.7× | yes | sat | 180 |

### bench4 split_basic

compile: interpreted 3 ms, 24 hb; compiled 0 ms, 3 hb

| N | clauses | enc. ms interp. | enc. ms comp. | ratio | hb interp. | hb comp. | ratio | same | answer | solve ms |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 42 | 2 | 0 | 2× | 27 | 2 | 13.5× | yes | unsat | 14 |
| 2 | 449 | 15 | 0 | 15× | 187 | 7 | 26.7× | yes | unsat | 14 |
| 3 | 2138 | 63 | 1 | 63× | 853 | 25 | 34.1× | yes | unsat | 21 |
| 4 | 4801 | 139 | 3 | 46× | 1906 | 52 | 36.7× | yes | unsat | 22 |
| 5 | 8656 | 245 | 5 | 49× | 3433 | 90 | 38.1× | yes | unsat | 22 |
| 6 | 13815 | 385 | 8 | 48× | 5474 | 141 | 38.8× | yes | sat | 22 |
| 7 | 22727 | 631 | 12 | 53× | 9000 | 227 | 39.6× | yes | sat | 22 |
| 8 | 31712 | 868 | 18 | 48× | 12561 | 313 | 40.1× | yes | sat | 38 |
| 9 | 42572 | 1169 | 23 | 51× | 16854 | 418 | 40.3× | yes | sat | 39 |
| 10 | 55465 | 1522 | 31 | 49× | 21950 | 542 | 40.5× | yes | sat | 40 |

