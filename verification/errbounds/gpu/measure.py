"""Measured error of the row sum, mean and softmax_fwd kernels against the Lean bounds.

Run from the repo root on a GPU: `uv run python verification/errbounds/gpu/measure.py`.
Writes outputs/: exp_core.json (the exhaustive exp check), results.jsonl (one line per case and
kernel), summary.txt, and the PTX lines of the exp, reciprocal and fused multiply-add sites.

The bounds are the formulas of verification/errbounds/ErrBounds (Final.lean, RealExp.lean),
evaluated in float64 for each row's launch: H = T + kv + ktx (+ S for a split row).
"""

import json
import math
import os
import re
import sys
import time
from pathlib import Path

OUT = Path("outputs")
OUT.mkdir(exist_ok=True)
os.environ.setdefault("CUTE_DSL_KEEP_PTX", "1")
os.environ.setdefault("CUTE_DSL_KEEP", "ptx")
os.environ.setdefault("CUTE_DSL_DUMP_DIR", str((OUT / "ptx").resolve()))
(OUT / "ptx").mkdir(exist_ok=True)

import torch  # noqa: E402

from sol_eval.cases import dev_cases, heldout_cases, heldout_seed, make_tensor  # noqa: E402
from sol_kernels.elementwise import VECTOR_BYTES, elementwise_builder  # noqa: E402
from sol_kernels.reduction import BLOCK, MAX_SPLITS, pow2_ceil, reduction_builder  # noqa: E402
from sol_kernels.reduction_ops import REDUCTION_OPS, softmax_fwd_builder  # noqa: E402
import cutlass.cute as cute  # noqa: E402

U = 2.0 ** -24                  # float32 unit roundoff
ETA_MUL = 2.0 ** -150           # a float32 product's underflow error
OUT_U = {torch.float32: 0.0, torch.bfloat16: 2.0 ** -8, torch.float16: 2.0 ** -11}
OUT_ETA = {torch.float32: 0.0, torch.bfloat16: 2.0 ** -134, torch.float16: 2.0 ** -25}
RC = 110.0                      # the cap in RealExp.E_of_core
OPS = {r.name: r for r in REDUCTION_OPS}
dev = torch.device("cuda")


def pw(h):
    """(1 + u)^h - 1 without cancellation."""
    return math.expm1(h * math.log1p(U))


# ---- the exhaustive check of the exp the kernels call: cute.math.exp(a - b) ----

def exp_core(r_max=1024.0, chunk=1 << 26):
    """Every float32 y in [-r_max, 0]: the error of exp(y - 0) as the kernels compute it.
    Returns eta_c (the largest error where exp(y) < 2^-126) and, per integer bin k, the largest
    max(err - eta_c, 0) / exp(y) over |y| <= k + 1 (cumulative, so eps_c(R) = bins[ceil(R) - 1])."""
    f = lambda a, b: cute.math.exp(a - b)
    lo = 0x80000000
    hi = int(torch.tensor([-r_max], dtype=torch.float32).view(torch.int32).item()) & 0xFFFFFFFF
    nb = int(r_max)
    tiny = 2.0 ** -126
    eta = 0.0
    rel = torch.zeros(nb, dtype=torch.float64, device=dev)
    fns = {}
    start = lo
    while start <= hi:
        m = min(chunk, hi - start + 1)
        bits = torch.arange(start, start + m, dtype=torch.int64, device=dev)
        y = (bits - (1 << 32) * (bits >= (1 << 31))).to(torch.int32).view(torch.float32)
        z = torch.zeros_like(y)
        if m not in fns:
            fns[m] = elementwise_builder(f, y, z, out_like=torch.empty(m, dtype=torch.float32, device="meta"),
                                         common_dtype=torch.float32)
        e = torch.empty_like(y)
        fns[m](y, z, out=e)
        ref = torch.exp(y.double())
        err = (e.double() - ref).abs()
        small = ref < tiny
        if small.any():
            eta = max(eta, err[small].max().item())
        r = ((err - tiny).clamp(min=0) / ref).nan_to_num(0.0)
        r[small] = 0.0
        k = (-y.double()).clamp(max=nb - 1e-9).floor().long()
        rel.scatter_reduce_(0, k, r, reduce="amax")
        start += m
    eta_c = max(eta, tiny)
    cum = torch.cummax(rel, 0).values.tolist()
    return {"r_max": r_max, "eta_c": eta_c, "eta_c_measured": eta, "eps_c_cum": cum}


def eps_E(core, R):
    """The exp model's eps_E and eta_E for a row of range R (RealExp.lean): for R <= RC,
    E_of_core_small, eps_E = (1 + eps_c) e^(u R) - 1 and eta_E = eta_c; above, E_of_core with the
    cap RC, eps_E = (1 + eps_c) e^(u RC) - 1 and eta_E = eta_c + (2 + eps_c) e^(-(1 - u) RC).
    eps_c is the exhaustive check's over [-(1 + u) R, 0]."""
    k = min(len(core["eps_c_cum"]) - 1, max(0, math.ceil((1 + U) * R) - 1))
    ec = core["eps_c_cum"][k]
    if R <= RC:
        return (1 + ec) * math.exp(U * R) - 1, core["eta_c"], ec
    return (1 + ec) * math.exp(U * RC) - 1, core["eta_c"] + (2 + ec) * math.exp(-(1 - U) * RC), ec


# ---- the launch the builder picks, as in reduction_builder ----

def launch(rows, n, elsize, fused):
    sms = torch.cuda.get_device_properties(dev).multi_processor_count
    vec = VECTOR_BYTES // elsize if n > 1 else 1
    windows = -(-n // vec)
    tx = min(BLOCK, pow2_ceil(windows))
    ty = BLOCK // tx
    blocks = -(-rows // ty)
    splits = min(-(-4 * sms // max(blocks, 1)), windows // (4 * tx))
    splits = 1 if fused else max(1, min(splits, MAX_SPLITS))
    return vec, tx, splits


def heights(rows, n, offset, elsize, fused):
    """H for each row: rows start at element offset + r * n of a 16-byte aligned allocation."""
    vec, tx, S = launch(rows, n, elsize, fused)
    kv, ktx = vec.bit_length() - 1, tx.bit_length() - 1
    out = []
    for r in range(rows):
        shift = (offset + r * n) % vec
        n_win = -(-(n + shift) // vec)
        T = -(-n_win // (S * tx))
        out.append(T + kv + ktx + (0 if S == 1 else S))
    return out, (vec, tx, S)


def cases():
    for c in dev_cases():
        yield "dev", c
    for c in heldout_cases():
        yield "heldout", c


def main():
    t0 = time.time()
    core = exp_core()
    (OUT / "exp_core.json").write_text(json.dumps(core))
    print(f"exp core: eta_c {core['eta_c']:.3e}, eps_c(1) {core['eps_c_cum'][0] / U:.2f} u, "
          f"eps_c(16) {core['eps_c_cum'][15] / U:.2f} u, eps_c(128) {core['eps_c_cum'][127] / U:.2f} u, "
          f"eps_c(1024) {core['eps_c_cum'][-1] / U:.2f} u ({time.time() - t0:.0f} s)", flush=True)

    res = open(OUT / "results.jsonl", "w")
    for split, c in cases():
        if c.values not in ("normal", "wide"):  # the bounds assume finite rows
            continue
        gen = torch.Generator(device=dev)
        gen.manual_seed(c.seed)
        x = make_tensor(c, gen)
        rows, n = x.shape
        x64 = x.double()
        A = x64.abs().sum(1)
        s64 = x64.sum(1)
        uo, eo = OUT_U[c.dtype], OUT_ETA[c.dtype]
        base = {"split": split, "case": str(c), "dtype": str(c.dtype).removeprefix("torch."), "n": n,
                "rows": rows, "values": c.values}

        # sum and mean
        H, (vec, tx, S) = heights(rows, n, c.offset, x.element_size(), False)
        Ht = torch.tensor(H, dtype=torch.float64, device=dev)
        kappa = torch.expm1(Ht * math.log1p(U))
        for name in ("sum", "mean"):
            out = torch.empty(rows, dtype=c.dtype, device=dev)
            reduction_builder(OPS[name], x, dims=(1,), outs_like=(out,))(x, out=(out,))
            if name == "sum":
                ref, scale, k = s64, A, kappa
                core_b = k * A
            else:
                ref, scale = s64 / n, A / n
                k = torch.expm1((Ht + 2) * math.log1p(U))
                core_b = k * scale + ETA_MUL
            bound = uo * (ref.abs() + core_b) + core_b + eo  # round_out to a 16-bit output
            err = (out.double() - ref).abs()
            tref = getattr(torch, name)(x, 1)
            terr = (tref.double() - ref).abs()
            ratio = (err / bound).max().item()
            res.write(json.dumps({**base, "op": name, "vec": vec, "tx": tx, "splits": S, "H_max": max(H),
                                  "ratio_max": ratio, "ratio_torch_max": (terr / bound).max().item(),
                                  "err_over_uA_max": (err / (U * scale)).max().item(),
                                  "within": bool((err <= bound).all())}) + "\n")

        # softmax_fwd
        H, (vec, tx, S) = heights(rows, n, c.offset, x.element_size(), True)
        y = torch.empty_like(x)
        softmax_fwd_builder(x)(x, out=y)
        y64 = torch.softmax(x64, 1)
        R = (x64.max(1).values - x64.min(1).values).tolist()
        err = (y.double() - y64).abs()
        terr = (torch.softmax(x, 1).double() - y64).abs()
        worst, worst_t, within, theta_max, eps_max = 0.0, 0.0, True, 0.0, 0.0
        for r in range(rows):
            eE, hE, _ = eps_E(core, R[r])
            rho = (1 + U) ** 2 * (1 + eE + n * hE + ETA_MUL)
            theta = math.expm1(H[r] * math.log(rho))
            if theta >= 1:
                within = None
                continue
            kap = (1 + U) ** 2 * (1 + eE) / (1 - theta) - 1
            alpha = (1 + U) ** 2 * hE / (1 - theta) + ETA_MUL
            b = ((1 + uo) * (1 + kap) - 1) * y64[r] + (1 + uo) * alpha + eo
            q = (err[r] / b).max().item()
            worst = max(worst, q)
            worst_t = max(worst_t, (terr[r] / b).max().item())
            within = within and q <= 1
            theta_max, eps_max = max(theta_max, theta), max(eps_max, eE)
        res.write(json.dumps({**base, "op": "softmax_fwd", "vec": vec, "tx": tx, "H_max": max(H),
                              "R_max": max(R), "epsE_over_u_max": eps_max / U, "theta_over_u_max": theta_max / U,
                              "ratio_max": worst, "ratio_torch_max": worst_t, "within": within}) + "\n")
        res.flush()
    res.close()
    summarize()
    ptx_sites()
    print(f"done in {time.time() - t0:.0f} s", flush=True)


def summarize():
    rows = [json.loads(line) for line in open(OUT / "results.jsonl")]
    lines = [f"held-out seed {heldout_seed()}. ratio = measured error / proved bound, max over the rows",
             "(and elements) of each case; 'torch' is torch's own error against the same bound.", ""]
    for op in ("sum", "mean", "softmax_fwd"):
        for split in ("dev", "heldout"):
            for dt in ("float32", "bfloat16", "float16"):
                sel = [r for r in rows if r["op"] == op and r["split"] == split and r["dtype"] == dt]
                if not sel:
                    continue
                bad = [r["case"] for r in sel if r["within"] is False]
                vac = [r["case"] for r in sel if r["within"] is None]
                rs = sorted(r["ratio_max"] for r in sel)
                line = (f"{op:11s} {split:7s} {dt:8s} {len(sel):3d} cases  ratio max {rs[-1]:.3g} median "
                        f"{rs[len(rs) // 2]:.3g}  torch max {max(r['ratio_torch_max'] for r in sel):.3g}  "
                        f"H up to {max(r['H_max'] for r in sel)}")
                if op == "softmax_fwd":
                    line += (f"  eps_E up to {max(r['epsE_over_u_max'] for r in sel):.1f}u"
                             f"  theta up to {max(r['theta_over_u_max'] for r in sel):.0f}u")
                else:
                    line += f"  err/(u sum|x|) up to {max(r['err_over_uA_max'] for r in sel):.2f}"
                line += f"  outside: {bad or 'none'}" + (f"  vacuous: {len(vac)}" if vac else "")
                lines.append(line)
    lines.append("")
    lines.append("fp32 per row length (dev, normal values): H, err/(u sum|x|) or ratio")
    for op in ("sum", "mean", "softmax_fwd"):
        sel = sorted((r for r in rows if r["op"] == op and r["split"] == "dev" and r["dtype"] == "float32"
                      and r["values"] == "normal" and "off" in r["case"] and "-off0-" in r["case"]),
                     key=lambda r: r["n"])
        cells = [f"{r['n']}:H={r['H_max']},r={r['ratio_max']:.3g}" +
                 (f",e={r['err_over_uA_max']:.2f}" if op != "softmax_fwd" else "") for r in sel]
        lines.append(f"{op}: " + " ".join(cells))
    (OUT / "summary.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines), flush=True)


def ptx_sites():
    """The PTX lines that the model's operations compile to, for the record."""
    keep = re.compile(r"\b(ex2|rcp|div|fma|mul\.f32|sub\.f32|add\.f32|lg2)\b")
    out = []
    for p in sorted((OUT / "ptx").rglob("*.ptx")):
        hits = [line.strip() for line in p.read_text().splitlines() if keep.search(line)]
        out.append(f"== {p.name}: {len(hits)} lines")
        out += hits[:400]
    (OUT / "ptx_sites.txt").write_text("\n".join(out) + "\n")


if __name__ == "__main__":
    sys.exit(main())
