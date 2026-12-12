"""Keys that share a direction, rho from 0.8 to 1.0: the worst error, in units of the fixed
rule's scale (the bound is 6) over 3 shapes and 2 seeds, of kda_fwd on the GPU and of two
wrong kernels emulated on the CPU (the state rounded to bf16 at every token, and between
chunks), under the scale before this change and after it. The reference and the scales run
in float64 on the GPU. A probe for PR 16's open question, not a test.

    uv run python tools/kda_corr_sweep.py > corr_sweep.jsonl
"""
import json
import sys
from pathlib import Path

import torch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tests"))
from test_kda import chunked, r16, recurrent  # noqa: E402

from sol_eval import kda  # noqa: E402
from sol_eval.check import error  # noqa: E402
from sol_kernels.kda_fwd import kda_fwd_builder  # noqa: E402

RHOS = [0.8 + 0.025 * i for i in range(9)]


def old_sum_size(q, k, v, g, beta, h0=None):
    """kda.sum_size before this change: every key erases along itself in full, and the size of
    a write is the root sum of squares of v and the terms of k^T S."""
    q, k, v, g, beta = (t.double() for t in (q, k, v, g, beta))
    B, T, H, K = q.shape
    S = h0.double().clone() if h0 is not None else q.new_zeros(B, H, K, K)
    W, V = torch.zeros_like(S), torch.zeros_like(S)
    rss = torch.empty_like(v)
    for t in range(T):
        decay = g[:, t].exp()[..., None]
        S, W = S * decay, W * decay
        V = V * (decay * (1 - beta[:, t, :, None, None] * k[:, t, ..., None] ** 2)) ** 2
        kS = torch.einsum("bhk,bhkv->bhv", k[:, t], S)
        kS_rss = torch.einsum("bhk,bhkv->bhv", k[:, t] ** 2, S**2).sqrt()
        write = (beta[:, t, :, None] * k[:, t]).abs()[..., None] * (v[:, t] ** 2 + kS_rss**2).sqrt()[:, :, None, :]
        W, V = torch.maximum(W, write), V + write**2
        S = S + torch.einsum("bhk,bhv->bhkv", k[:, t], beta[:, t, :, None] * (v[:, t] - kS))
        rss[:, t] = K**-0.5 * torch.einsum("bhk,bhkv->bhv", q[:, t] ** 2, S**2 + V).sqrt()
    rms = S.pow(2).mean(dim=-2, keepdim=True).sqrt().expand_as(S)
    size = torch.maximum(torch.maximum(rms, W), V.sqrt())
    return rss, torch.finfo(torch.bfloat16).eps / torch.finfo(torch.float32).eps * size


def worst(y, ref, ss):
    return [round(error(yi.cpu(), ri, "fixed", si).max().item(), 2) for yi, ri, si in zip(y, ref, ss)]


def gpu_kernel(x):
    xc = [t.cuda() for t in x]
    out = kda.make_out(*xc)
    kda_fwd_builder(*xc)(*xc, out=out)
    torch.cuda.synchronize()
    return out


rows = []
CASES = [(2, 4, 1000, True), (3, 7, 200, False), (3, 7, 500, False)]  # (batch, heads, seq, initial state)
for d in (64, 128):
    for gate in ("mixed", "none"):
        for rho in RHOS:
            for (B, H, T, h0), seed in [(c, s) for c in CASES for s in (0, 1)]:
                case = kda.KDACase(B, H, T, d, h0, gate, seed, key_corr=round(rho, 3))
                x = kda.make_inputs(case, torch.Generator().manual_seed(seed))
                xg = [t.cuda() if t is not None else None for t in x]
                y = gpu_kernel(x)
                ref, old, new = ([t.cpu() for t in f(*xg)] for f in (kda.ref64, old_sum_size, kda.sum_size))
                rec = dict(case=str(case), d=d, gate=gate, rho=round(rho, 3), seed=seed,
                           kernel_old=worst(y, ref, old), kernel_new=worst(y, ref, new),
                           tok16_new=worst(recurrent(*x, state=r16), ref, new),
                           chunk16_new=worst(chunked(*x, state=r16), ref, new))
                rows.append(rec)
                print(json.dumps(rec), flush=True)

print("d    gate   rho    kernel (old scale)  kernel (new)  bf16 per token  bf16 per chunk   [o, state], worst of 6 runs",
      file=sys.stderr)
for d in (64, 128):
    for gate in ("mixed", "none"):
        for rho in RHOS:
            rs = [r for r in rows if r["d"] == d and r["gate"] == gate and r["rho"] == round(rho, 3)]
            w = {k: [max(r[k][i] for r in rs) for i in (0, 1)] for k in ("kernel_old", "kernel_new", "tok16_new", "chunk16_new")}
            print(f"{d:<4} {gate:<6} {rho:.3f}  {w['kernel_old']!s:<18}  {w['kernel_new']!s:<12}  "
                  f"{w['tok16_new']!s:<14}  {w['chunk16_new']!s}", file=sys.stderr)
