# Times the reference at 16, 64 and 256 rounds on every distinct perf case count.
import sol_eval.reference as R
from sol_eval.ops import OPS
from sol_eval.run import make_inputs

counts = {}
for name, op in OPS.items():
    for case in op.perf_cases:
        inputs, options = make_inputs(op, case), op.options(case)
        key = (op.flops(*inputs, **options) if op.flops else 0,
               sum(x.nbytes for x in inputs), op.make_out(*inputs).nbytes)
        counts.setdefault(key, name)
        del inputs

print(f"{'op':24} {'GFLOP':>8} {'MiB r':>8} {'MiB w':>8}" + "".join(f"{f'{r} rounds':>13}" for r in (16, 64, 256)))
times = {}
for rounds in (16, 64, 256):
    R.ROUNDS = rounds
    R.compile_reference.cache_clear()
    R.reference.cache_clear()
    for key in counts:
        times[key, rounds] = R.reference(*key)
for key, name in counts.items():
    f, r, w = key
    row = "".join(f"{times[key, n]['us']:9.1f} us " for n in (16, 64, 256))
    clocks = "  ".join(f"{times[key, n]['sm_mhz']:.0f}/{times[key, n]['mem_mhz']:.0f}" for n in (16, 64, 256))
    print(f"{name:24} {f/1e9:8.1f} {r/2**20:8.1f} {w/2**20:8.1f} {row} sm/mem MHz {clocks}")
