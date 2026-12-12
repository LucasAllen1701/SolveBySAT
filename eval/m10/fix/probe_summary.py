"""10d-fix steps 2.3 and 5: from a probe's CSV, the worker's CPU time and memory at the last step (the edit or the
time limit message), when its CPU time last grew, and the cadical processes after the step.
usage: python3 eval/m10/fix/probe_summary.py CSV..."""
import csv, sys
for f in sys.argv[1:]:
    rows = [l for l in open(f) if not l.startswith('#')]
    marks = [l.strip() for l in open(f) if l.startswith('#')]
    r = [x for x in csv.DictReader(rows) if x['worker_cpu_s']]
    te = float(marks[-1].split()[1])
    before = [x for x in r if float(x['t_s']) <= te]
    after = [x for x in r if float(x['t_s']) > te]
    c0 = float(before[-1]['worker_cpu_s'])
    last_growth = te
    prev = c0
    for x in after:
        c = float(x['worker_cpu_s'])
        if c > prev + 0.02: last_growth = float(x['t_s'])
        prev = c
    peak = max(float(x['worker_rss_mb']) for x in r if float(x['t_s']) >= te - 5)
    cad = max(int(x['cadical']) for x in after if float(x['t_s']) > te + 2) if any(float(x['t_s']) > te + 2 for x in after) else 0
    print(f"{f}: step at {te:.2f} s; worker CPU {c0:.2f} s then, {float(after[-1]['worker_cpu_s']):.2f} s at the end "
          f"(+{float(after[-1]['worker_cpu_s']) - c0:.2f} s); CPU last grew at {last_growth:.2f} s "
          f"({last_growth - te:.2f} s after the step); peak memory {peak:.0f} MB, at the end {float(after[-1]['worker_rss_mb']):.0f} MB; "
          f"cadical processes from 2 s after the step: {cad}")
