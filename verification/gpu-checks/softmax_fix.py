"""Candidate fixes for softmax_fwd's fp32 low lean, measured against torch.softmax and the kernel.
fp32, 64 and 32,768 columns, normal and wide values, 3 seeds. Each emulation splits a row the way
the kernel's team does (S strided states, S = min(1024, n): element j goes to state j % S), runs the
online update over each state, merges the states in a binary tree, and finishes with rcp and the
epilogue. Variants:
  current     the kernel's update: m = max, rescale by fp32 exp(small - m), epilogue exp(x - m) * r.
  accurate    as current, but every rescale/merge factor is exp computed in float64, then rounded.
  pow2        carry the running max as an integer k in the log2 domain: terms are exp2(x*log2e - k)
              (argument rounded once, as an fma would), rescales are exact powers of two, and the
              epilogue uses the same terms and k, so sum and output share every rounding.
  two_pass    final max first, then fp32 exp(x - m) summed, epilogue exp(x - m) * (1/s).
Errors are the harness's signed error in fp32 eps (max_scaled); 'sum' is the signed relative error
of the row sum (in the variant's own scale) against float64, in fp32 eps."""
import json, sys, torch
sys.path.insert(0, "verify")
from gpu_checks import signed_error, make_inputs, Acc
from sol_eval.ops import OPS
from sol_eval.cases import Case

op = OPS["softmax_fwd"]
EPS = torch.finfo(torch.float32).eps
LOG2E = 1.4426950408889634
out = open("outputs/softmax_fix.jsonl", "w")

def tree(st, comb):
    while st[0].shape[-1] > 1:
        h = st[0].shape[-1] // 2
        st = comb(tuple(a[..., :h] for a in st), tuple(a[..., h:] for a in st))
    return tuple(a[..., 0] for a in st)

def run_me(X, rescale):  # current / accurate
    R, n = X.shape; S = min(1024, n); V = X.view(R, n // S, S)
    m = V[:, 0].clone(); s = torch.ones_like(m)
    for j in range(1, n // S):
        x = V[:, j]; mn = torch.maximum(m, x); small = torch.minimum(m, x)
        e_term = torch.where(small == mn, torch.ones_like(x), torch.exp(small - mn))
        e_res = torch.where(small == mn, torch.ones_like(x), rescale(small - mn))
        s = torch.where(x > m, s * e_res + 1.0, s + e_term); m = mn
    def comb(a, b):
        mm = torch.maximum(a[0], b[0])
        return (mm, a[1] * rescale(a[0] - mm) + b[1] * rescale(b[0] - mm))
    m, s = tree((m, s), comb)
    m = m[:, None]; s = s[:, None]
    return torch.exp(X - m) * (1.0 / s), s, torch.exp(X.double() - m.double()).sum(-1, keepdim=True)

def t_of(X, k):  # fl(x*log2e - k), as one fma with a split constant would give
    return (X.double() * LOG2E - k.double()).float()

def run_pow2(X):
    R, n = X.shape; S = min(1024, n); V = X.view(R, n // S, S)
    k = torch.ceil(V[:, 0].double() * LOG2E).float(); s = torch.exp2(t_of(V[:, 0], k))
    for j in range(1, n // S):
        x = V[:, j]; kn = torch.maximum(k, torch.ceil(x.double() * LOG2E).float())
        s = torch.ldexp(s, (k - kn).int()) + torch.exp2(t_of(x, kn)); k = kn
    def comb(a, b):
        kk = torch.maximum(a[0], b[0])
        return (kk, torch.ldexp(a[1], (a[0] - kk).int()) + torch.ldexp(b[1], (b[0] - kk).int()))
    k, s = tree((k, s), comb)
    k = k[:, None]; s = s[:, None]
    return torch.exp2(t_of(X, k)) * (1.0 / s), s, torch.exp2(X.double() * LOG2E - k.double()).sum(-1, keepdim=True)

def run_two_pass(X):
    m = X.amax(-1, keepdim=True); e = torch.exp(X - m); s = e.sum(-1, keepdim=True)
    return e * (1.0 / s), s, torch.exp(X.double() - m.double()).sum(-1, keepdim=True)

def acc_exp(d):
    return torch.exp(d.double()).float()

d = -20 * torch.rand(1 << 22, device="cuda"); t = d * LOG2E
print(json.dumps({"exp_lean_eps": ((torch.exp(d).double() - torch.exp(d.double())) / (EPS * torch.exp(d.double()))).mean().item(),
                  "exp2_lean_eps": ((torch.exp2(t).double() - torch.exp2(t.double())) / (EPS * torch.exp2(t.double()))).mean().item()}), flush=True)
for n, rows in ((64, 1024), (32768, 256)):
    acc = {k: Acc() for k in ("kernel", "torch", "current", "accurate", "pow2", "two_pass")}
    sacc = {k: Acc() for k in ("current", "accurate", "pow2", "two_pass")}
    for values in ("normal", "wide"):
        for seed in range(3):
            X, = make_inputs(op, Case(rows, n, torch.float32, values=values, seed=seed))
            ref = torch.softmax(X.double(), -1)
            Y = torch.empty_like(X); op.build(X)(X, out=Y)
            acc["kernel"].add(signed_error(Y, ref, "max_scaled"))
            acc["torch"].add(signed_error(torch.softmax(X, -1), ref, "max_scaled"))
            for k, f in (("current", lambda X: run_me(X, torch.exp)), ("accurate", lambda X: run_me(X, acc_exp)),
                         ("pow2", run_pow2), ("two_pass", run_two_pass)):
                y, s, s64 = f(X)
                acc[k].add(signed_error(y, ref, "max_scaled"))
                sacc[k].add(((s.double() - s64) / (EPS * s64)).flatten())
            del X, Y, ref
            torch.cuda.empty_cache()
    rec = {"n": n, "rows": rows, **{k: a.stats() for k, a in acc.items()}, **{"sum_" + k: a.stats() for k, a in sacc.items()}}
    out.write(json.dumps(rec) + "\n"); out.flush()
    print(json.dumps({"n": n, **{k: [round(v["mean"], 4), round(v["rms"], 3)] for k, v in rec.items() if isinstance(v, dict)}}), flush=True)
