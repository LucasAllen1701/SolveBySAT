#!/usr/bin/env bash
# The defaults stage of milestone 9 (M9_PLAN 6.14, "The close", item 1): a measurement, reported, not a stop.
# The Lean suite (9b-2's files) in two settings, both at Lean's default maxHeartbeats (200000; a file's own
# `set_option maxHeartbeats … in` keeps its value), both with the bounds model check:
#   off       every milestone 9 option off, by -D (iffEq, rewrite, rewriteLiberal, rewriteMiddle, cases, induction,
#             inductionProofFields, byCases, byContra; eqTrans and rewriteTrim on), as before 6.14;
#   defaults  the tactic's defaults: SOLVE_BY_SAT_NO_PINS=1 (the files' pin_option lines do nothing) and no -D.
# An option set in a call keeps its value in both settings. Each call appends its outcome and its heartbeats (in
# thousands, the unit of maxHeartbeats, before the least-N search) to solve_by_sat.outcomeLog. Reported: proofs at the
# same least N, lower and higher; proofs gained; proofs lost, each listed, with the reason (heartbeats, or another
# outcome); the 10 most expensive calls of each setting. A decoder, internal or model-check error (not under a testing
# mutation) is a bug: it fails the script. The logs go to eval/m9end/lean_suite/.
set -uo pipefail
cd "$(dirname "$0")/.."
# 10b (M10_PLAN 7.2, decision 2): the Lean test files run compiled, as users run the tactic: the package's shared
# library as a plugin (a bare `lake env lean` runs the tactic interpreted)
SBS_PLUGIN=--plugin=.lake/build/lib/libSolveBySat_SolveBySat.so
lake build SolveBySat SolveBySat:shared Test.EvalNamed Test.Pin >/dev/null || exit 1
files="${M9END_FILES:-Test/M2.lean Test/M3.lean Test/M4Lean.lean Test/M5Lean.lean Test/M7Lean.lean Test/M8Probe.lean Test/M8C1Lean.lean Test/M9Lean.lean Test/M9a5Lean.lean Test/M9cLean.lean Test/M9c2Lean.lean Test/M9b2Lean.lean}"
out=eval/m9end/lean_suite
rm -rf "$out"; mkdir -p "$out"
status=0
off="-Dsolve_by_sat.iffEq=false -Dsolve_by_sat.rewrite=false -Dsolve_by_sat.eqTrans=true -Dsolve_by_sat.rewriteTrim=true \
-Dsolve_by_sat.rewriteLiberal=false -Dsolve_by_sat.rewriteMiddle=false -Dsolve_by_sat.cases=false \
-Dsolve_by_sat.induction=false -Dsolve_by_sat.inductionProofFields=false -Dsolve_by_sat.byCases=false \
-Dsolve_by_sat.byContra=false"
for s in off defaults; do
  for f in $files; do
    b=$(basename $f)
    o="$out/$s.$b.out"; : > "$o"
    t0=$(date +%s)
    if [ $s = off ]; then
      lake env lean $SBS_PLUGIN $off -Dsolve_by_sat.checkBounds=true -Dsolve_by_sat.outcomeLog="$o" "$f" > "$out/$s.$b.log" 2>&1
    else
      SOLVE_BY_SAT_NO_PINS=1 lake env lean $SBS_PLUGIN -Dsolve_by_sat.checkBounds=true -Dsolve_by_sat.outcomeLog="$o" "$f" \
        > "$out/$s.$b.log" 2>&1
    fi
    echo "$s $b $(( $(date +%s) - t0 ))" >> "$out/times.txt"
    if grep -v " mutant " "$o" | grep -qE "decoder failed|solve_by_sat: internal|violates the node bounds"; then
      echo "FAIL $s $f: a decoder, internal or model-check error"
      grep -v " mutant " "$o" | grep -m3 -E "decoder failed|internal|node bounds"; status=1
    fi
  done
done
python3 - "$out" $files <<'PY' | tee "$out/SUMMARY.txt"
import sys, os, re
d, files = sys.argv[1], [os.path.basename(f) for f in sys.argv[2:]]
def outcomes(s, b):
    m, hb = {}, {}
    for l in open(os.path.join(d, f"{s}.{b}.out")):
        pos, rest = l.rstrip("\n").split(" ", 1)
        if rest.startswith("# heartbeats "): hb.setdefault(pos, []).append(int(rest.split()[-1]))
        elif rest.startswith("mutant # ") or rest.startswith("# "): continue
        else: m.setdefault(pos, []).append(rest)
    return m, hb
def timeouts(s, b):
    # positions with a heartbeat timeout in the file's own messages
    t = set()
    for l in open(os.path.join(d, f"{s}.{b}.log")):
        mm = re.match(r"(\S+?):(\d+):(\d+): error.*maximum number of heartbeats", l)
        if mm: t.add(f"{mm.group(1)}:{mm.group(2)}:{mm.group(3)}")
    return t
n = dict(calls=0, same=0, lower=0, higher=0, gained=0, lost=0, noproof=0, other=0, changed=0)
lost, lines, hbs = [], [], {"off": [], "defaults": []}
for b in files:
    (off, hoff), (dfl, hdfl) = outcomes("off", b), outcomes("defaults", b)
    for s, h in (("off", hoff), ("defaults", hdfl)):
        oc = off if s == "off" else dfl
        for pos, v in h.items(): hbs[s].append((max(v), pos, "; ".join(oc.get(pos, ["(no outcome: a timeout)"]))))
    tdfl = timeouts("defaults", b)
    for pos in sorted(set(off) | set(dfl), key=lambda p: (p.split(":")[0], int(p.split(":")[1]), int(p.split(":")[2]))):
        xs, ys = sorted(off.get(pos, [])), sorted(dfl.get(pos, []))
        for k in range(max(len(xs), len(ys))):
            x = xs[k] if k < len(xs) else None; y = ys[k] if k < len(ys) else None
            n["calls"] += 1
            mx = re.search(r"proof least (\d+)", x or ""); my = re.search(r"proof least (\d+)", y or "")
            if mx and my:
                a, c = int(mx.group(1)), int(my.group(1))
                if a == c: n["same"] += 1
                elif c < a: n["lower"] += 1; lines.append(f"LOWER {pos}: least {a} off, {c} with the defaults")
                else: n["higher"] += 1; lines.append(f"HIGHER {pos}: least {a} off, {c} with the defaults")
            elif mx:
                n["lost"] += 1
                why = "heartbeats (200000)" if (y is None and pos in tdfl) else ("no outcome logged" if y is None else y)
                lost.append(f"LOST {pos}: proof least {mx.group(1)} off; with the defaults: {why}")
            elif my:
                n["gained"] += 1; lines.append(f"GAINED {pos}: '{x}' off, proof least {my.group(1)} with the defaults")
            elif x == y:
                if x and x.startswith("noproof"): n["noproof"] += 1
                else: n["other"] += 1
            else:
                n["changed"] += 1
                why = " (heartbeats, 200000)" if (y is None and pos in tdfl) else ""
                lines.append(f"CHANGED {pos}: '{(x or '(none)')[:150]}' off, '{(y or '(none)')[:150]}' with the defaults{why}")
print("The Lean suite, every milestone 9 option off against the defaults (M9_PLAN 6.14), at 200000 heartbeats")
print(f"{n['calls']} calls: {n['same']} proved at the same least N, {n['lower']} lower, {n['higher']} higher; "
      f"{n['gained']} gained; {n['lost']} lost; {n['noproof']} no proof in both; {n['other']} other outcomes the same "
      f"in both; {n['changed']} other outcomes changed")
for l in lost + lines: print(l)
for s in ("off", "defaults"):
    print(f"The 10 most expensive calls, {s} (heartbeats in thousands, before the least-N search):")
    for v, pos, oc in sorted(hbs[s], key=lambda t: (-t[0], t[1]))[:10]:
        print(f"  {v:>8} {pos} {oc[:100]}")
PY
[ $status -eq 0 ] && echo "measurement done (no decoder, internal or model-check error)" || echo "FAIL: a decoder, internal or model-check error"
exit $status
