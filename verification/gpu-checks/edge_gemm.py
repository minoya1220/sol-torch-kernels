"""Edge cases for the GEMM beyond the harness: NaN and inf in A, K = 1 and 2, the matrix-vector
path (M or N = 1), and A just under the 2^31-element span the builder asserts. Compared with a
float64 matmul element by element, NaN where the reference is NaN.

    python edge_gemm.py OUTDIR
"""

import json
import os
import sys

import torch

from sol_kernels.gemm import gemm_builder


def compare(c, ref):
    a, r = c.double(), ref
    an, rn, ai, ri = torch.isnan(a), torch.isnan(r), torch.isinf(a), torch.isinf(r)
    fin = ~(an | rn | ai | ri)
    # error over the size of the terms: sum |a_ik b_kj| bounds what rounding can do
    err = (a - r).abs()[fin]
    return {"max_abs_err": err.max().item() if err.numel() else 0.0,
            "nan_mismatch": int((an != rn).sum()), "inf_mismatch": int(((ai != ri) & ~an & ~rn).sum()),
            "kernel_nan": int(an.sum()), "ref_nan": int(rn.sum())}


def run(a, b):
    out = torch.empty(a.shape[0], a.shape[1], b.shape[2], dtype=a.dtype, device="cuda")
    fn = gemm_builder(a, b, out_like=out)
    fn(a, b, out=out)
    torch.cuda.synchronize()
    return out


def main(outdir):
    os.makedirs(outdir, exist_ok=True)
    g = torch.Generator("cuda").manual_seed(4)
    def rnd(*s):
        return torch.randn(*s, generator=g, device="cuda").to(torch.bfloat16)
    cases = []
    for m, n, k in ((1, 300, 77), (300, 1, 77), (1, 1, 5000), (129, 131, 1), (129, 131, 2), (65, 63, 33)):
        cases.append((f"{m}x{n}x{k}", rnd(1, m, k), rnd(1, k, n)))
    a, b = rnd(1, 200, 96), rnd(1, 96, 150)
    a_nan = a.clone(); a_nan[0, 17, 40] = float("nan")
    a_inf = a.clone(); a_inf[0, 150, 3] = float("inf")
    cases += [("nan-in-A-row17", a_nan, b), ("inf-in-A-row150", a_inf, b)]
    b_big = (b * 1e30)
    cases.append(("B-times-1e30-overflow", a, b_big))
    results = []
    for name, a, b in cases:
        try:
            r = compare(run(a, b), a.double() @ b.double())
        except AssertionError as e:
            r = {"rejected": str(e)}
        except Exception as e:
            r = {"error": f"{type(e).__name__}: {e}"}
        results.append({"case": name, **r})
        print(json.dumps(results[-1]), flush=True)

    # A with a span just under 2^31 elements: M = 2^31 // K - 1 rows, small N
    k, n = 1024, 64
    m = (2**31 - 1) // k
    name = f"A-span-near-2^31-{m}x{n}x{k}"
    try:
        a = torch.randn(1, m, k, device="cuda", dtype=torch.bfloat16, generator=g)
        b = rnd(1, k, n)
        c = run(a, b)
        rows = torch.tensor(list(range(4)) + list(range(m - 300, m)), device="cuda")
        r = compare(c[0, rows], a[0, rows].double() @ b[0].double())
        del a, c
    except AssertionError as e:
        r = {"rejected": str(e)}
    except Exception as e:
        r = {"error": f"{type(e).__name__}: {e}"}
    torch.cuda.empty_cache()
    results.append({"case": name, **r})
    print(json.dumps(results[-1]), flush=True)
    json.dump(results, open(os.path.join(outdir, "edge_gemm.json"), "w"), indent=1)


if __name__ == "__main__":
    main(sys.argv[1])
