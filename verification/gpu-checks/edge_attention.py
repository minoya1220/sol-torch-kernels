"""Edge cases for attention_fwd beyond the harness: tiny and huge scales, NaN and inf in the
inputs, and a q just under the 2^31-element limit the builder asserts. Each result is compared
with a float64 softmax(q k^T * scale) v on the same rows, element by element, NaN where the
reference is NaN.

    python edge_attention.py OUTDIR
"""

import json
import os
import sys

import torch

from sol_kernels.attention_fwd import attention_fwd_builder


def ref64(q, k, v, causal, scale):
    """float64 attention and natural-log LSE for (b, h, sq, d) q and (b, kvh, sk, d) k, v."""
    rep = q.shape[1] // k.shape[1]
    k, v = k.double().repeat_interleave(rep, 1), v.double().repeat_interleave(rep, 1)
    s = q.double() @ k.transpose(-1, -2) * scale
    if causal:  # torch's is_causal: query i sees keys 0..i (top-left)
        sq, sk = s.shape[-2:]
        s = s.masked_fill(torch.ones(sq, sk, dtype=torch.bool, device=s.device).triu(1), float("-inf"))
    lse = torch.logsumexp(s, -1)
    return torch.softmax(s, -1) @ v, lse


def compare(out, lse, ro, rl):
    """Worst relative error where both are finite, and counts of NaN/inf disagreements."""
    res = {}
    for name, a, r in (("out", out.double(), ro), ("lse", lse.double(), rl)):
        an, rn = torch.isnan(a), torch.isnan(r)
        ai, ri = torch.isinf(a), torch.isinf(r)
        fin = ~(an | rn | ai | ri)
        err = ((a - r).abs() / r.abs().clamp_min(1e-3))[fin]
        res[name] = {"max_rel_err": err.max().item() if err.numel() else 0.0,
                     "nan_mismatch": int((an != rn).sum()), "inf_mismatch": int(((ai != ri) & ~an & ~rn).sum()),
                     "kernel_nan": int(an.sum()), "ref_nan": int(rn.sum())}
    return res


def run(q, k, v, causal, scale):
    fn = attention_fwd_builder(q, k, v, is_causal=causal, scale=scale)
    out = torch.empty_like(q)
    lse = torch.empty(q.shape[:3], dtype=torch.float32, device=q.device)
    fn(q, k, v, out=out, lse=lse)
    torch.cuda.synchronize()
    return out, lse


def small_cases():
    g = torch.Generator("cuda").manual_seed(4)
    def rnd(*s, dtype=torch.bfloat16):
        return torch.randn(*s, generator=g, device="cuda").to(dtype)
    cases = []
    for causal in (False, True):
        for scale in (1e-39, 1e-42, 1e-30, 1e-8, 30.0, 1e3):
            cases.append((f"scale={scale}-causal={causal}", rnd(1, 2, 97, 64), rnd(1, 2, 130, 64), rnd(1, 2, 130, 64), causal, scale))
        q, k, v = rnd(1, 2, 70, 64), rnd(1, 2, 70, 64), rnd(1, 2, 70, 64)
        k[0, 1, 33] = float("nan")
        cases.append((f"nan-in-k-row33-causal={causal}", q, k, v, causal, None))
        q2 = q.clone(); q2[0, 0, 5, 7] = float("inf")
        cases.append((f"inf-in-q-causal={causal}", q2, k.nan_to_num(), v, causal, None))
        v2 = v.clone(); v2[0, 0, 64, 0] = float("inf")
        cases.append((f"inf-in-v-row64-causal={causal}", q, k.nan_to_num(), v2, causal, None))
        k3 = k.nan_to_num().clone(); k3[0, 0, 3] = -1e4
        cases.append((f"key-score-very-negative-causal={causal}", q, k3, v, causal, None))
    return cases


def main(outdir):
    os.makedirs(outdir, exist_ok=True)
    results = []
    for name, q, k, v, causal, scale in small_cases():
        s = q.shape[-1] ** -0.5 if scale is None else scale
        try:
            out, lse = run(q, k, v, causal, scale)
            r = compare(out, lse, *ref64(q, k, v, causal, s))
        except AssertionError as e:
            r = {"rejected": str(e)}
        except Exception as e:
            r = {"error": f"{type(e).__name__}: {e}"}
        results.append({"case": name, **r})
        print(json.dumps(results[-1]), flush=True)

    # q just under 2^31 elements: grouped-query, one kv head, so k and v stay small
    for causal in (False, True):
        sq = (2**31 - 1) // (64 * 128)  # heads 64, d 128
        name = f"q-near-2^31-elements-sq={sq}-causal={causal}"
        try:
            g = torch.Generator("cuda").manual_seed(4)
            q = torch.randn(1, 64, sq, 128, device="cuda", dtype=torch.bfloat16, generator=g)
            k = torch.randn(1, 1, 4096 if not causal else sq, 128, device="cuda", dtype=torch.bfloat16, generator=g)
            if causal:
                k = None  # sk = sq would make k as large as q / 64; fine, but the causal reference rows need all keys
                k = torch.randn(1, 1, sq, 128, device="cuda", dtype=torch.bfloat16, generator=g)
            v = torch.randn_like(k)
            out, lse = run(q, k, v, causal, None)
            # check the first and last query rows of the first and last heads
            rows = list(range(0, 4)) + list(range(sq - 4, sq))
            worst = {}
            for h in (0, 63):
                qs = q[:, h:h + 1, rows]
                if causal:  # row i sees keys 0..i: compute per row
                    ro, rl = [], []
                    for j, i in enumerate(rows):
                        o1, l1 = ref64(qs[:, :, j:j + 1], k[:, :, :i + 1], v[:, :, :i + 1], False, 128 ** -0.5)
                        ro.append(o1); rl.append(l1)
                    ro, rl = torch.cat(ro, 2), torch.cat(rl, 2)
                else:
                    ro, rl = ref64(qs, k, v, False, 128 ** -0.5)
                c = compare(out[:, h:h + 1, rows], lse[:, h:h + 1, rows], ro, rl)
                worst[f"head{h}"] = c
            r = {"checked_rows": rows, **worst}
            del q, k, v, out, lse
            torch.cuda.empty_cache()
        except AssertionError as e:
            r = {"rejected": str(e)}
        except Exception as e:
            r = {"error": f"{type(e).__name__}: {e}"}
            torch.cuda.empty_cache()
        results.append({"case": name, **r})
        print(json.dumps(results[-1]), flush=True)
    json.dump(results, open(os.path.join(outdir, "edge_attention.json"), "w"), indent=1)


if __name__ == "__main__":
    main(sys.argv[1])
