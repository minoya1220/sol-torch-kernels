"""The real softmax_fwd kernel with the proposed fix applied locally (no branch changed): the rescale
factor exp(m_old - m_new) computed in float64, then rounded to fp32, in the online update and in
the merge; the per-element terms stay fp32. fp32 accuracy against float64 (harness signed error,
max_scaled) for the kernel as on main, the patched kernel and torch.softmax, at 64 and 32,768
columns; and median time over 50 runs of each at 65,536 x 64 and 4,096 x 32,768.
Variant 'acc64' computes the float64 factor on every element (both select arms are evaluated);
'merge64' patches only the merge, to split the cost."""
import json, sys, dataclasses, traceback, torch
sys.path.insert(0, "verify")
import cutlass, cutlass.cute as cute
from cutlass import Float32, Float64
from gpu_checks import signed_error, make_inputs, Acc
from sol_eval.ops import OPS
from sol_eval.cases import Case
from sol_kernels import reduction_ops as R
from sol_kernels.reduction import reduction_builder

def exp64(d):
    return Float32(cute.math.exp(Float64(d)))

def upd64(s, xs, i):
    x = xs[0]; m = R.fmax(s[0], x); small = R.fmin(s[0], x)
    same = small == m
    e = R.select(same, 1.0, cute.math.exp(small - m))
    e_res = R.select(same, 1.0, exp64(small - m))
    return m, R.select(x > s[0], s[1] * e_res + 1.0, s[1] + e)

def comb64(a, b):
    m = R.fmax(a[0], b[0])
    sa = R.select(a[0] == m, a[1], a[1] * exp64(a[0] - m))
    sb = R.select(b[0] == m, b[1], b[1] * exp64(b[0] - m))
    return m, sa + sb

variants = {"main": None,
            "acc64": dataclasses.replace(R.SOFTMAX_FWD, name="softmax_fwd_acc64", update=upd64, combine=comb64),
            "merge64": dataclasses.replace(R.SOFTMAX_FWD, name="softmax_fwd_merge64", combine=comb64)}
op = OPS["softmax_fwd"]
def build(name, X):
    if name == "main":
        return op.build(X)
    return reduction_builder(variants[name], X, dims=(X.dim() - 1,), outs_like=(torch.empty_like(X, device="meta"),))
def run(name, X):
    if name == "torch":
        return torch.softmax(X, -1)
    Y = torch.empty_like(X); build(name, X)(X, out=Y); return Y

ok = {}
for name in ("main", "acc64", "merge64"):
    try:
        X = torch.randn(4, 64, device="cuda"); run(name, X); torch.cuda.synchronize(); ok[name] = True
    except Exception:
        ok[name] = False; print(json.dumps({"variant": name, "build_error": traceback.format_exc()[-1500:]}), flush=True)
names = [n for n in ("main", "acc64", "merge64") if ok[n]] + ["torch"]
out = open("outputs/softmax_fix_kernel.jsonl", "w")
for n_cols, rows in ((64, 1024), (32768, 256)):
    acc = {k: Acc() for k in names}
    for values in ("normal", "wide"):
        for seed in range(3):
            X, = make_inputs(op, Case(rows, n_cols, torch.float32, values=values, seed=seed))
            ref = torch.softmax(X.double(), -1)
            for k in names:
                acc[k].add(signed_error(run(k, X), ref, "max_scaled"))
            del X, ref; torch.cuda.empty_cache()
    rec = {"n": n_cols, **{k: a.stats() for k, a in acc.items()}}
    out.write(json.dumps(rec) + "\n"); out.flush()
    print(json.dumps({"n": n_cols, **{k: [round(v["mean"], 4), round(v["rms"], 3)] for k, v in rec.items() if isinstance(v, dict)}}), flush=True)
for shape in ((65536, 64), (4096, 32768)):
    X = torch.randn(*shape, device="cuda"); Y = torch.empty_like(X)
    t = {}
    for k in names:
        f = (lambda: torch.softmax(X, -1)) if k == "torch" else (lambda fn=build(k, X): fn(X, out=Y))
        for _ in range(5): f()
        torch.cuda.synchronize(); ts = []
        for _ in range(50):
            a = torch.cuda.Event(enable_timing=True); b = torch.cuda.Event(enable_timing=True)
            a.record(); f(); b.record(); b.synchronize(); ts.append(a.elapsed_time(b))
        ts.sort(); t[k] = round(ts[len(ts) // 2] * 1000, 1)
    rec = {"shape": list(shape), "median_us": t}
    out.write(json.dumps(rec) + "\n"); out.flush(); print(json.dumps(rec), flush=True)
    del X, Y; torch.cuda.empty_cache()
