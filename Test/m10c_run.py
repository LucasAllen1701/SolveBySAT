#!/usr/bin/env python3
"""Milestone 10, stage 10c (M10_PLAN 4, amendment 7.3): the final evaluation and the limits study.

  python3 Test/m10c_run.py setup              the samples and the specs (eval/m10/), from tags m7-data and m9-data
  python3 Test/m10c_run.py runs check         the consistency check (9a-5's strict_B on this machine, 10 GB)
  python3 Test/m10c_run.py runs pilot|full [--publish]   the parts below (the pilot: 5 runs of each)
  python3 Test/m10c_run.py project            eval/m10/pilot/PROJECTION.md from the pilot's times
  python3 Test/m10c_run.py check              every stop rule again, on every result
  python3 Test/m10c_run.py status             eval/m10/STATUS.md
  python3 Test/m10c_run.py refs               the report's reference records: eval/m10/ref_L1.jsonl, ref_L2.jsonl
                                              (each goal's stage record), ref_m7.jsonl (milestone 7's), from the tags

The parts (run directories eval/m10/runs/<name>/), the stop rules of 4.1 (SOLVE_BY_SAT_EVAL_M10, exit 19) on in each:
  check     9a-5's strict_B (40 specs, its flags), 9a-5's limits, 10 GB; mode `same` against 9a-5's records
  off       the 600 sample goals, every milestone 9 option off (nodeBounds, exclusivePairs: milestone 8's tactic)
  defaults  the 600, the defaults (iffEq, rewrite with eqTrans and rewriteTrim, cases); mode `regr` against off
  bang      the goals the defaults did not prove, the second phase of solve_by_sat! (the defaults with rewriteMiddle,
            induction, inductionProofFields); mode `regr` against defaults
  L1        the 15 benchmark goals of 7.3, each in its stage's setting (three driver calls, one per setting)
  L2        the 50 goals of eval/m10/sample_L2.txt in 9a-5's strict setting
The final evaluation (off, defaults, bang): solver 20 s, N loop 120 s, watchdog 300 s, P = 1, 24 GB, N from 1 to 10,
shards of 50. The limits study (L1, L2): solver 300 s, N loop 1,800 s, watchdog 3,600 s, 24 GB, N from 1 to 12, shards
of 1 (the slice's peak memory per run).
"""
import collections, hashlib, json, os, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "Test"))
from eval_driver import m10_stop  # noqa: E402

OUT = os.path.join(ROOT, "eval", "m10")
BASE = "nodeBounds,exclusivePairs"
RWC = BASE + ",rewriteTrim,iffEq,rewrite,cases"
PHASE2 = RWC + ",rewriteMiddle,induction,inductionProofFields"
PILOT = 5
FINAL_LIM = {"cap": 24000, "watchdog": 300, "shard": 50}
STUDY_LIM = {"cap": 24000, "watchdog": 3600, "shard": 1}
CHECK_LIM = {"cap": 10000, "watchdog": 300, "shard": 50}
STUDY_FIELDS = {"nmax": 12, "solver_s": 300, "loop_s": 1800}
OTHER_STOPS = ("SOLVE_BY_SAT_EVAL_COMPARE", "SOLVE_BY_SAT_EVAL_M9A3", "SOLVE_BY_SAT_EVAL_M9A4", "SOLVE_BY_SAT_EVAL_M9B",
               "SOLVE_BY_SAT_EVAL_M9BM", "SOLVE_BY_SAT_EVAL_M9A5", "SOLVE_BY_SAT_EVAL_M9C", "SOLVE_BY_SAT_EVAL_M9C2",
               "SOLVE_BY_SAT_EVAL_M9B2")
# 7.3: the pre-registered md5 sums
MD5 = {"final": "944cc58e53ee2b4ce17ee1e83d29bab1", "sample.tsv": "d8d14e366d9b928b77f9dc0e4306f338",
       "sample_L2.txt": "d1f935ec5e7b11132109f7626dfc5396"}
# 7.3: group L1, by benchmark, and the stage run each comes from
L1 = {"bench": ("m9b/runs/B_all", ["div_add", "div_mul_of_or", "list_forall_mem_cons", "list_mem_append_comm",
                                   "list_mem_map_of_forall", "list_mem_singleton", "order_ge_or_lt_of_le",
                                   "parity_even_add", "set_union_inter_distrib"]),
      "bench2": ("m9c/runs/B2_rwci", ["list_nil_or_cons", "list_append_nil", "list_mem_append_right"]),
      "bench3": ("m9c2/runs/B3_rwci", []),
      "bench4": ("m9b2/runs/B4_rwcbcci", ["split_eq_trichotomy", "mixed_split_rewrite", "mixed_split_exists"])}
L1_MEM = "m9bm/runs/mem_B_all"   # 9b-m's memory reruns of B_all (7.3: "with 9b-m's memory reruns")


def load(path):
    if not os.path.exists(path):
        return []
    out = []
    for line in open(path):
        line = line.strip()
        if line:
            try:
                out.append(json.loads(line))
            except json.JSONDecodeError:
                pass
    return out


def jdump(path, rows):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        for r in rows:
            f.write(json.dumps(r, sort_keys=True) + "\n")


def md5(path):
    return hashlib.md5(open(path, "rb").read()).hexdigest()


def show(tag, path):
    """A file of a tag, as text (the tags are archives: read, never checked out here)."""
    return subprocess.run(["git", "show", f"{tag}:{path}"], cwd=ROOT, capture_output=True, text=True, check=True).stdout


def jl(text):
    return [json.loads(x) for x in text.splitlines() if x.strip()]


def rank(seed, keys):
    return sorted(keys, key=lambda k: (hashlib.sha256(f"{seed}:{k}".encode()).hexdigest(), k))


# ---------------------------------------------------------------- setup (step 3)

def setup():
    os.makedirs(OUT, exist_ok=True)
    fin_text = show("m7-data", "eval/final/results.jsonl")
    if hashlib.md5(fin_text.encode()).hexdigest() != MD5["final"]:
        print("STOP: eval/final/results.jsonl on m7-data has another md5")
        return 1
    fin = {r["key"]: r for r in jl(fin_text)}
    # the sample of 4.1 and 7.3
    tiers = {t: [k for k in fin if k.startswith(f"main:{t}/")] for t in "AB"}
    print(f"population: A {len(tiers['A'])}, B {len(tiers['B'])}")
    sample = {t: rank(10001, tiers[t])[:300] for t in "AB"}
    with open(os.path.join(OUT, "sample.tsv"), "w") as f:
        for t in "AB":
            for k in sample[t]:
                f.write(f"{t}\t{k}\n")
    # group L2 of 4.2 and 7.3
    sR = jl(show("m9-data", "eval/m9a5/runs/strict_R/results.jsonl"))
    pop = sorted({r["key"] for r in sR if r["outcome"] in ("timeout", "crash")})
    print(f"L2 population: {len(pop)} ({dict(collections.Counter(r['outcome'] for r in sR if r['key'] in pop))})")
    l2 = rank(10002, pop)[:50]
    with open(os.path.join(OUT, "sample_L2.txt"), "w") as f:
        for k in l2:
            f.write(k + "\n")
    bad = [n for n in ("sample.tsv", "sample_L2.txt") if md5(os.path.join(OUT, n)) != MD5[n]]
    for n in ("sample.tsv", "sample_L2.txt"):
        print(f"{n}: md5 {md5(os.path.join(OUT, n))} (7.3: {MD5[n]})")
    if bad:
        print(f"STOP: {', '.join(bad)} differ from 7.3's md5")
        return 1
    print(f"sample: A {sum(fin[k]['outcome'] == 'proved' for k in sample['A'])} proved in milestone 7, "
          f"B {sum(fin[k]['outcome'] == 'proved' for k in sample['B'])} (7.3: 13 and 86)")
    # the final evaluation's specs: milestone 7's (its H and tier), without its baselines
    m7 = {s["key"]: s for s in jl(show("m7-data", "eval/specs_full.jsonl"))}
    specs = []
    for t in "AB":
        for k in sample[t]:
            s = dict(m7[k])
            s["baselines"] = False
            specs.append(s)
    jdump(os.path.join(OUT, "specs_final.jsonl"), specs)
    # L1: the stages' results, checked against 7.3's list
    mem = {r["key"]: r for r in jl(show("m9-data", f"eval/{L1_MEM}/results.jsonl"))}
    l1, msgs = [], []
    for run, (path, want) in L1.items():
        res = {r["key"]: r for r in jl(show("m9-data", f"eval/{path}/results.jsonl"))}
        if run == "bench":
            res.update({k: r for k, r in mem.items() if k in res})
        sp = {s["key"]: s for s in jl(show("m9-data", f"eval/{path}/specs_full.jsonl"))}
        notp = sorted(k for k, r in res.items() if r["outcome"] != "proved")
        got = sorted(k.split(":", 1)[1] for k in notp)
        if got != sorted(want):
            msgs.append(f"{path}: not proved {got}, 7.3 lists {sorted(want)}")
        for k in notp:
            flags = ",".join(res[k].get("enc_flags", []))
            s = dict(sp[k], **STUDY_FIELDS)
            s["flags"], s["from"] = flags, path
            s["baselines"] = False
            l1.append(s)
    if msgs:
        for m in msgs:
            print("STOP: " + m)
        return 1
    jdump(os.path.join(OUT, "specs_L1.jsonl"), l1)
    # L2: 9a-5's strict_R specs, its flags
    spR = {s["key"]: s for s in jl(show("m9-data", "eval/m9a5/runs/strict_R/specs_full.jsonl"))}
    fl = {tuple(r.get("enc_flags", [])) for r in sR if r["key"] in l2}
    if len(fl) != 1:
        print(f"STOP: L2's goals ran with several flag sets {fl}")
        return 1
    l2s = [dict(spR[k], **STUDY_FIELDS, flags=",".join(next(iter(fl))), baselines=False) for k in l2]
    jdump(os.path.join(OUT, "specs_L2.jsonl"), l2s)
    # the consistency check: 9a-5's strict_B, its specs and flags, against its records
    sB = jl(show("m9-data", "eval/m9a5/runs/strict_B/results.jsonl"))
    spB = jl(show("m9-data", "eval/m9a5/runs/strict_B/specs_full.jsonl"))
    flB = {tuple(r.get("enc_flags", [])) for r in sB}
    jdump(os.path.join(OUT, "specs_check.jsonl"), spB)
    jdump(os.path.join(OUT, "ref_check.jsonl"), sB)
    lines = [f"{n}\t{md5(os.path.join(OUT, n))}\t{len(load(os.path.join(OUT, n)))}" for n in
             ("specs_final.jsonl", "specs_L1.jsonl", "specs_L2.jsonl", "specs_check.jsonl", "ref_check.jsonl")]
    lines += [f"sample.tsv\t{md5(os.path.join(OUT, 'sample.tsv'))}\t600",
              f"sample_L2.txt\t{md5(os.path.join(OUT, 'sample_L2.txt'))}\t50"]
    open(os.path.join(OUT, "inputs_md5.txt"), "w").write("\n".join(lines) + "\n")
    print("\n".join(lines))
    print(f"L1 flags: {dict(collections.Counter(s['flags'] for s in l1))}; L2 flags: {l2s[0]['flags']}; "
          f"check flags: {flB}")
    return 0


# ---------------------------------------------------------------- the runs (steps 4, 5)

def pilot_of(sp):
    """5 runs of a part: a systematic sample (every len/5-th spec from the first), or all if fewer (9b-m's rule)."""
    if len(sp) <= PILOT:
        return list(sp)
    k = len(sp) // PILOT
    return sp[::k][:PILOT]


def results_of(name):
    return {r["key"]: r for r in load(os.path.join(OUT, "runs", name, "results.jsonl"))}


def part_specs(name, which):
    """(specs, expect rows) of a part, for the pilot or the whole."""
    fin = load(os.path.join(OUT, "specs_final.jsonl"))
    if name == "check":
        ref = {r["key"]: r for r in load(os.path.join(OUT, "ref_check.jsonl"))}
        sp = load(os.path.join(OUT, "specs_check.jsonl"))
        return sp, [{"key": s["key"], "mode": "same", "ref": ref.get(s["key"])} for s in sp]
    if name == "off":
        sp = pilot_of(fin) if which == "pilot" else fin
        return sp, [{"key": s["key"], "mode": "plain"} for s in sp]
    if name == "defaults":
        sp = pilot_of(fin) if which == "pilot" else fin
        off = results_of("off")
        return sp, [{"key": s["key"], "mode": "regr", "ref": off.get(s["key"])} for s in sp]
    if name == "bang":
        base = pilot_of(fin) if which == "pilot" else fin
        d = results_of("defaults")
        sp = [s for s in base if s["key"] in d and d[s["key"]].get("outcome") != "proved"]
        return sp, [{"key": s["key"], "mode": "regr", "ref": d.get(s["key"])} for s in sp]
    if name in ("L1", "L2"):
        allsp = load(os.path.join(OUT, f"specs_{name}.jsonl"))
        sp = pilot_of(allsp) if which == "pilot" else allsp
        return sp, [{"key": s["key"], "mode": "plain"} for s in sp]
    raise SystemExit(f"unknown part {name}")


def flags_of(name):
    return {"check": RWC, "off": BASE, "defaults": RWC, "bang": PHASE2}.get(name)


def limits_of(name):
    return CHECK_LIM if name == "check" else STUDY_LIM if name in ("L1", "L2") else FINAL_LIM


def run_part(name, which, pub):
    d = os.path.join(OUT, "runs", name)
    os.makedirs(d, exist_ok=True)
    sp, exp = part_specs(name, which)
    if name == "bang" and any(e["ref"] is None for e in exp):
        print("bang: a goal without its defaults record", flush=True)
        return 1
    expect = os.path.join(d, f"expect_{which}.jsonl")
    jdump(expect, exp)
    lim = limits_of(name)
    # one driver call per flag set (L1 has three; every other part one)
    groups = collections.OrderedDict()
    for s in sp:
        groups.setdefault(s.get("flags") or flags_of(name), []).append(s)
    rc = 0
    for gi, (flags, gsp) in enumerate(groups.items()):
        path = os.path.join(d, f"specs_{which}" + (f"_{gi}" if len(groups) > 1 else "") + ".jsonl")
        jdump(path, gsp)
        env = dict(os.environ, SOLVE_BY_SAT_EVAL_FLAGS=flags, SOLVE_BY_SAT_EVAL_M10=expect)
        for v in OTHER_STOPS:
            env.pop(v, None)
        hook = [] if not pub else ["--after-shard", f"python3 {os.path.join(ROOT, 'Test/m10c_run.py')} publish "
                                                    f"'eval/m10: runs {name}'"]
        p = subprocess.run(["python3", os.path.join(ROOT, "Test/eval_driver.py"), "run", path, d,
                            "--cap-mb", str(lim["cap"]), "--watchdog", str(lim["watchdog"]),
                            "--shard-size", str(lim["shard"])] + hook, cwd=ROOT, env=env)
        rc = p.returncode
        if rc:
            break
    if pub:
        publish(f"eval/m10: runs {which} {name}, {len(load(os.path.join(d, 'results.jsonl')))} results" +
                (f" (exit {rc})" if rc else ""))
    return rc


def runs(which, pub):
    names = ["check"] if which == "check" else ["off", "defaults", "bang", "L1", "L2"]
    for name in names:
        rc = run_part(name, "full" if which == "check" else which, pub)
        if rc:
            print(f"m10c runs: {name} exited {rc}; stopping", flush=True)
            return rc
    return 0


def run_time(r, watchdog):
    if "total_ms" in r:
        return r["total_ms"] / 1000
    if r.get("outcome") == "crash":
        return r.get("elapsed_s") or watchdog
    return watchdog


def project():
    lines = ["# 10c pilot: projection of the whole stage (M10_PLAN 4.3)", "",
             "| part | pilot runs | mean s per run (a crash at its elapsed time, or the watchdog) | runs in the part | "
             "projected h for the rest |", "| --- | ---: | ---: | ---: | ---: |"]
    tot = 0.0
    for name in ("off", "defaults", "bang", "L1", "L2"):
        res = results_of(name)
        pil_sp, _ = part_specs(name, "pilot")
        pil = [res[s["key"]] for s in pil_sp if s["key"] in res]
        wd = limits_of(name)["watchdog"]
        if name == "bang":
            # the part's size is known only after "defaults": the pilot's share of goals not proved, times 600
            pd = [results_of("defaults").get(s["key"]) for s in pilot_of(load(os.path.join(OUT, "specs_final.jsonl")))]
            share = sum(1 for r in pd if r and r.get("outcome") != "proved") / max(1, len(pd))
            n = round(600 * share)
        elif name in ("L1", "L2"):
            n = len(load(os.path.join(OUT, f"specs_{name}.jsonl")))
        else:
            n = 600
        if not pil:
            lines.append(f"| {name} | 0 | | {n} | |")
            continue
        m = sum(run_time(r, wd) for r in pil) / len(pil)
        h = m * max(0, n - len(pil)) / 3600
        tot += h
        lines.append(f"| {name} | {len(pil)} | {m:.1f} | {n} | {h:.2f} |")
    lines += ["", f"- **Total: {tot:.1f} h** for the runs left (the bound of 4.3 is 96 h).",
              "- `bang`'s size is projected from the pilot's share of goals the defaults did not prove.",
              "- The driver adds the import (about 10 s) per shard: 12 shards in each final part, one per run in L1 and L2 "
              "(about 11 min in all)."]
    os.makedirs(os.path.join(OUT, "pilot"), exist_ok=True)
    open(os.path.join(OUT, "pilot", "PROJECTION.md"), "w").write("\n".join(lines) + "\n")
    print("\n".join(lines))
    return 0


def check():
    n, stops = 0, []
    for name in ("check", "off", "defaults", "bang", "L1", "L2"):
        if not results_of(name):
            continue
        _, exp = part_specs(name, "full")
        exp = {e["key"]: e for e in exp}
        for r in results_of(name).values():
            n += 1
            m = m10_stop(exp.get(r["key"]), r)
            if m:
                stops.append((name, r["key"], m))
    for s in stops:
        print(f"STOP {s[0]} {s[1]}: {s[2]}")
    print(f"10c check: {n} records, {len(stops)} stops")
    return 19 if stops else 0


def status():
    lines = ["# eval/m10: status of stage 10c (M10_PLAN 4, 7.3)", "", f"Updated {time.strftime('%Y-%m-%d %H:%M:%S')}.", ""]
    for name in ("check", "off", "defaults", "bang", "L1", "L2"):
        d = os.path.join(OUT, "runs", name)
        rs = load(os.path.join(d, "results.jsonl"))
        c = collections.Counter(r.get("outcome") + (f"/{r['cause']}" if r.get("cause") else "") for r in rs)
        lines.append(f"- {name}: {len(rs)} results" + (": " + ", ".join(f"{k} {v}" for k, v in sorted(c.items())) if c else ""))
        stops = [x for x in load(os.path.join(d, "driver.jsonl")) if "stop" in x]
        if stops:
            lines.append("  - stops: " + "; ".join(f"{x.get('key')}: {x.get('reason', x['stop'])}" for x in stops))
    open(os.path.join(OUT, "STATUS.md"), "w").write("\n".join(lines) + "\n")


def publish(msg):
    """Commit eval/m10 (only) and push m10; a busy index is retried, and a failure is reported, never fatal."""
    status()
    for _ in range(10):
        a = subprocess.run(["git", "add", "eval/m10"], cwd=ROOT, capture_output=True, text=True)
        if a.returncode == 0:
            if subprocess.run(["git", "diff", "--cached", "--quiet", "--", "eval/m10"], cwd=ROOT).returncode == 0:
                return
            c = subprocess.run(["git", "commit", "-q", "-m", msg + "\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
                                "--", "eval/m10"], cwd=ROOT, capture_output=True, text=True)
            if c.returncode == 0:
                subprocess.run(["git", "push", "-q", "origin", "m10"], cwd=ROOT, capture_output=True)
                return
        time.sleep(30)
    print(f"publish failed: {msg}", flush=True)


def refs():
    """The report's reference records (step 6): each L1 and L2 goal's record in its stage (L1 as setup reads it,
    with 9b-m's memory reruns), and milestone 7's final record of each sample goal, trimmed to the fields the report
    reads. Written to eval/m10/ref_L1.jsonl, ref_L2.jsonl, ref_m7.jsonl."""
    keep = ("key", "outcome", "N", "last_N", "cause", "timeout_kind", "total_ms", "enc_flags")
    trim = lambda r: {k: r[k] for k in keep if k in r}
    mem = {r["key"]: r for r in jl(show("m9-data", f"eval/{L1_MEM}/results.jsonl"))}
    l1 = {s["key"] for s in load(os.path.join(OUT, "specs_L1.jsonl"))}
    rows = []
    for run, (path, _) in L1.items():
        res = {r["key"]: r for r in jl(show("m9-data", f"eval/{path}/results.jsonl"))}
        if run == "bench":
            res.update({k: r for k, r in mem.items() if k in res})
        rows += [dict(trim(res[k]), stage=path) for k in sorted(res) if k in l1]
    l2 = {s["key"] for s in load(os.path.join(OUT, "specs_L2.jsonl"))}
    sR = jl(show("m9-data", "eval/m9a5/runs/strict_R/results.jsonl"))
    r2 = [dict(trim(r), stage="m9a5/runs/strict_R") for r in sorted(sR, key=lambda r: r["key"]) if r["key"] in l2]
    fin = load(os.path.join(OUT, "specs_final.jsonl"))
    m7 = {r["key"]: r for r in jl(show("m7-data", "eval/final/results.jsonl"))}
    r7 = [trim(m7[s["key"]]) for s in fin]
    for name, rr, n in (("ref_L1.jsonl", rows, len(l1)), ("ref_L2.jsonl", r2, len(l2)), ("ref_m7.jsonl", r7, len(fin))):
        if len(rr) != n:
            print(f"STOP: {name}: {len(rr)} records for {n} goals")
            return 1
        jdump(os.path.join(OUT, name), rr)
        print(f"{name}\t{md5(os.path.join(OUT, name))}\t{len(rr)}")
    return 0


def main(a):
    pub = "--publish" in a
    a = [x for x in a if x != "--publish"]
    if a == ["setup"]:
        return setup()
    if a == ["refs"]:
        return refs()
    if a == ["project"]:
        return project()
    if a == ["check"]:
        return check()
    if a[:1] == ["runs"] and a[1:] in (["check"], ["pilot"], ["full"]):
        return runs(a[1], pub)
    if a == ["status"]:
        status()
        return 0
    if a[:1] == ["publish"] and len(a) == 2:
        publish(a[1])
        return 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
