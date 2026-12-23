"""Summarize bias.jsonl: per op and output, the kernel's and torch's mean signed error (eps units)
and the kernel's standard error; flag outputs where the kernel's mean is more than 5 standard errors
from torch's and at least 0.005 eps away."""
import json, sys
rows = []
for path in sys.argv[1:]:
    for line in open(path):
        if not line.strip():
            continue
        r = json.loads(line)
        for j, (k, t) in enumerate(zip(r["kernel"], r["torch"])):
            if k.get("n", 0) == 0:
                continue
            se = abs(k["mean"] / k["z"]) if k["z"] else 0.0
            d = k["mean"] - t["mean"]
            flag = se > 0 and abs(d) > 5 * se and abs(d) >= 0.005
            rows.append((r["op"], j, k["n"], k["mean"], t["mean"], k["rms"], t["rms"], flag))
for op, j, n, mk, mt, rk, rt, flag in rows:
    if flag or "--all" in sys.argv:
        print(f"{op}[{j}] n={n} kernel mean {mk:+.4f} rms {rk:.3f} | torch mean {mt:+.4f} rms {rt:.3f}{'  <-' if flag else ''}")
