"""Tune the GEMM's tile table (src/sol_kernels/gemm_tiles.csv) on this GPU. Run on the card:

    uv run python tools/tune_gemm.py [--fresh] [--minutes 90]

One bf16 shape per key: A row-major (L=1, M, K) and B row-major (K, N). Keys are M, N and K as
the nearest power of 2 and whether both operands load 8 elements at a time; a "narrow" shape
(M, N and K odd) stands for every layout whose loads are narrower. Every tile that fits is first
checked against torch on a small shape, and one that is wrong is never timed. Every tile is timed
once in a random order, then the fastest three and the untuned default again in turn; a tile
must beat the default by 2% to replace it (see tune). The table is
saved after each key, so a stopped run keeps what it tuned and --fresh is needed to start over.
"""

import argparse
import random
import time
from statistics import median

import torch

from sol_kernels.gemm import TILE_TUNER, as_tile, default_tile, gemm_builder
from sol_kernels.tuner import benchmark

WIDE = [(m, n, k) for m in range(6, 16) for n in range(6, 16) for k in (6, 8, 10, 12, 14)
        if m + n + k <= 38 and m + n <= 28]
NARROW = [(m, n, k) for m in (8, 10, 12) for n in (8, 10, 12) for k in (8, 10, 12)]


def operands(M, N, K):
    a = torch.randn(1, M, K, dtype=torch.bfloat16, device="cuda")
    b = torch.randn(1, K, N, dtype=torch.bfloat16, device="cuda")
    return a, b, torch.empty(1, M, N, dtype=torch.bfloat16, device="cuda")


def wrong(a, b, out, config):
    """Whether this tile's product is far from torch's float32 one: a coarse check for a tile the kernel gets wrong."""
    gemm_builder(a, b, out_like=out, tile=as_tile(config))(a, b, out=out)
    ref = torch.bmm(a.float(), b.float())
    return not ((out.float() - ref).abs() <= 0.02 * ref.abs().max() + 1e-3).all()


def settings(M, N, K):
    """Iterations for about 30 ms of timing per tile, from the card's rough FLOP rate and bandwidth."""
    call = max(2 * M * N * K / 40e12, 2 * (M * K + K * N + M * N) / 400e9, 5e-6)
    iters = max(5, min(30, int(0.03 / call)))
    return {"bench_warmup_iters": 3, "bench_iters": iters, "bench_repeats": 3}


def tune(a, b, out, candidates, rng, finalists=3, rounds=3, margin=0.98):
    """Time every candidate once, in a random order, then the fastest few and the untuned default
    again, in turn, for `rounds` rounds. A tile replaces the default only if its median time is
    under `margin` times the default's. The card's clock falls under a long load, which favours
    whatever runs first in a single pass; and on large shapes the card's power limit sets the
    speed, so most tiles tie there and a tie keeps the default."""
    order = candidates[:]
    rng.shuffle(order)
    TILE_TUNER.gen_configs(a, b, out, candidates=order, autosave_config=False)
    t = default_tile(a.shape[1], b.shape[2])
    default = (t.m, t.n, t.k, t.stages, t.warps_m, t.warps_n)
    first = sorted(TILE_TUNER.timings, key=TILE_TUNER.timings.get)[:finalists]
    first = [c for c in first if c != default] + [default]
    times = {c: [] for c in first}
    for _ in range(rounds):
        for c in first:
            config = dict(zip(TILE_TUNER.names, c, strict=True))
            times[c].append(benchmark(TILE_TUNER.fn, a, b, out, **config, **TILE_TUNER.benchmark_settings))
    med = {c: median(v) for c, v in times.items()}
    best = min(first, key=med.get)
    if med[best] > margin * med[default]:
        best = default
    return dict(zip(TILE_TUNER.names, best, strict=True)), {c: round(v, 4) for c, v in med.items()}


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--fresh", action="store_true", help="drop this GPU's rows first")
    p.add_argument("--minutes", type=float, default=90, help="stop after this long, keeping what is tuned")
    args = p.parse_args()
    start = time.time()
    if args.fresh:
        TILE_TUNER.clear_configs()

    candidates = list(TILE_TUNER.candidates())
    bad = set()
    for shape in ((296, 264, 200), (299, 261, 203)):
        a, b, out = operands(*shape)
        for c in candidates:
            if wrong(a, b, out, c):
                bad.add(tuple(c.values()))
    print(f"{len(candidates)} tiles fit, {len(bad)} wrong: {sorted(bad)}", flush=True)
    candidates = [c for c in candidates if tuple(c.values()) not in bad]
    rng = random.Random(0)

    # the largest first, then the narrow ones, so that a run out of time leaves the small shapes
    wide = sorted(WIDE, key=lambda s: -sum(s))
    shapes = ([(2**m, 2**n, 2**k) for m, n, k in wide if sum((m, n, k)) >= 30]
              + [(2**m - 1, 2**n + 1, 2**k + 3) for m, n, k in NARROW]
              + [(2**m, 2**n, 2**k) for m, n, k in wide if sum((m, n, k)) < 30])
    for M, N, K in shapes:
        if time.time() - start > 60 * args.minutes:
            print("out of time", flush=True)
            break
        a, b, out = operands(M, N, K)
        keys = TILE_TUNER._prep_keys(a, b, out)
        if keys in TILE_TUNER.configs:
            continue
        TILE_TUNER.benchmark_settings = settings(M, N, K)
        t0 = time.time()
        config, finals = tune(a, b, out, candidates, rng)
        assert not wrong(a, b, out, config), (M, N, K, config)
        TILE_TUNER.configs[keys] = config
        TILE_TUNER.save_configs()
        print(M, N, K, keys, tuple(config.values()), finals, f"{time.time() - t0:.0f}s", flush=True)
        del a, b, out
        torch.cuda.empty_cache()


if __name__ == "__main__":
    main()
