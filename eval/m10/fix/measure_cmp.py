"""10d-fix step 5: the encoder's speed before and after (eval/m10/precompile/Measure.lean's records).
For each run after: the pooled ratio (the sum of encode_ms after over before, on the (goal, N) encoded in both with
encode_ms >= 10 before), the same text (dimacs_hash) at each (goal, N), and per goal the median of the ratios.
usage: python3 eval/m10/fix/measure_cmp.py BEFORE.jsonl AFTER.jsonl..."""
import json, sys, statistics

def load(f):
    d = {}
    for l in open(f):
        r = json.loads(l)
        if r.get('N', 0) > 0 and 'encode_ms' in r:
            d[(r['key'], r['N'])] = r
    return d

before = load(sys.argv[1])
for f in sys.argv[2:]:
    after = load(f)
    keys = [k for k in before if k in after]
    same = sum(before[k]['dimacs_hash'] == after[k]['dimacs_hash'] for k in keys)
    big = [k for k in keys if before[k]['encode_ms'] >= 10]
    sb = sum(before[k]['encode_ms'] for k in big)
    sa = sum(after[k]['encode_ms'] for k in big)
    print(f"{f}: {len(keys)} (goal, N) in both, same DIMACS text {same}; pooled over {len(big)} with >= 10 ms before: "
          f"{sa} / {sb} ms = {sa / sb:.3f}")
    goals = sorted({k[0] for k in big})
    for g in goals:
        rs = [after[k]['encode_ms'] / before[k]['encode_ms'] for k in big if k[0] == g]
        print(f"  {g}: median {statistics.median(rs):.3f} over {len(rs)} N")
