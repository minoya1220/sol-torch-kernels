"""Where softmax_fwd's low lean comes from. For each dtype and row length (63 rows, normal and
wide values, 3 seeds), the mean signed error in output eps (max_scaled, as the harness) of: the
kernel, torch.softmax, and fp32 emulations that differ in one step each. For fp32 outputs the
kernel's row reciprocal r is read off the output at the row's max (exp(0) * r is exact), so its
error against 1/sum in float64 is measured directly, and so is the error of exp alone."""
import json, sys, dataclasses, torch
sys.path.insert(0, "verify")
from gpu_checks import signed_error, make_inputs, Acc
from sol_eval.ops import OPS
from sol_eval.cases import Case, DTYPES, DEV_ROW_LENGTHS

op = OPS["softmax_fwd"]
out = open("outputs/softmax_bias.jsonl", "w")
def rel(x, r):  # signed relative error in fp32 eps
    return ((x.double() - r) / (torch.finfo(torch.float32).eps * r.abs())).flatten()

for dt in DTYPES:
    for n in sorted(set(DEV_ROW_LENGTHS)):
        acc = {k: Acc() for k in ("kernel", "torch", "div", "rcp_mul", "rcp64_mul", "exp", "r_kernel", "r_fp32sum", "sum_kernel")}
        for values in ("normal", "wide"):
            for seed in range(3):
                c = Case(63, n, dt, values=values, seed=seed)
                X, = make_inputs(op, c)
                Y = torch.empty_like(X); op.build(X)(X, out=Y)
                x64 = X.double(); ref = torch.softmax(x64, -1)
                T = torch.softmax(X, -1)
                xf = X.float(); m = xf.amax(-1, keepdim=True); d = xf - m
                e = torch.exp(d); s = e.sum(-1, keepdim=True)
                S64 = torch.exp(x64 - x64.amax(-1, keepdim=True)).sum(-1, keepdim=True)
                V = {"div": (e / s), "rcp_mul": e * (1.0 / s), "rcp64_mul": e * (1.0 / S64).float()}
                acc["kernel"].add(signed_error(Y, ref, "max_scaled"))
                acc["torch"].add(signed_error(T, ref, "max_scaled"))
                for k, v in V.items():
                    acc[k].add(signed_error(v.to(dt), ref, "max_scaled"))
                acc["exp"].add(rel(e, torch.exp(d.double())))
                acc["r_fp32sum"].add(rel((1.0 / s), 1.0 / S64))
                if dt == torch.float32:
                    rk = Y.gather(-1, xf.argmax(-1, keepdim=True))
                    acc["r_kernel"].add(rel(rk, 1.0 / S64))
                    acc["sum_kernel"].add(rel(1.0 / rk.double(), S64))
                del X, Y, T, e, d, xf, x64, ref
            torch.cuda.empty_cache()
        rec = {"dtype": str(dt).removeprefix("torch."), "n": n, **{k: a.stats() for k, a in acc.items()}}
        out.write(json.dumps(rec) + "\n"); out.flush()
        print(json.dumps({"dtype": rec["dtype"], "n": n, **{k: round(v["mean"], 4) for k, v in rec.items() if isinstance(v, dict) and v.get("n")}}), flush=True)
