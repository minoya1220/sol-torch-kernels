# Evaluation harness

The harness decides whether a kernel is correct and how fast it is. AI agents write the kernels, and the harness's verdict is their reward. That has two consequences. The owner must be able to read every line of the harness, so it stays small and plain. And it must hold up against an author who looks for gaps, so each gap that someone shows can be used gets a defence. `AGENTS.md` says how the repo is worked on.

The first version of this document (commit `c53bd7a`) was a full design: four isolated processes, static lint, audit hooks, CUPTI and `nsys` traces, sanitizers, a 30-flag catalogue and a 14-step plan. Most of that is kept below as a threat map rather than a build list. A defence from the map goes in when an exploit in `eval/exploits/` shows that the harness without it can be fooled.

## The kernel interface

An op is written as a builder, as in `minoya1220/kernels`:

```python
fn = softmax_fwd_builder(X)   # compiles for X's shape, dtype and pointer alignment
fn(X, out=Y)                  # launches on the current stream and returns Y
```

The builder compiles once; the returned function only launches. The harness builds once per case and then calls the function with tensors of the same shape, dtype and alignment. The harness checks torch in the same form (`torch.ops.aten._softmax.out` and its backward), so torch and the kernel are checked with the same code. It times torch in its usual call (`torch.softmax(X, -1)`, `torch.relu(x)`), because some out= forms launch an extra copy: `relu(x, out=)` runs relu and then copies into out.

Elementwise ops share one builder, `elementwise_builder(f, *inputs, out_like=, common_dtype=)`, where `f` is the op's function of float32 values. `sol_kernels/elementwise_ops.py` lists the ops as data: name, arity, `f` and the torch call to match. Run on meta tensors, the torch call gives the output's shape, strides and dtype (`out_like`), so the output is laid out as torch lays it out. The elementwise kernel is compiled per dtype, layout pattern and vector width, and takes shapes, strides and addresses at run time. It finds each row's alignment at run time and peels the unaligned head and tail of a row inside the same kernel.

Attention forward matches `torch.nn.functional.scaled_dot_product_attention` with no mask other than causal and no dropout: `attention_fwd_builder(q, k, v, is_causal=, scale=)`, with `q` of shape (batch, heads, Sq, D) and `k`, `v` of (batch, kv_heads, Sk, D). `is_causal` and `scale` are not tensors, so an op can name such arguments per case (`Op.options`), and the harness passes them to the builder, to torch and to the reference. The kernel compiles per dtype, head dim and causal flag, and takes the shapes at run time. It can also write each row's log-sum-exp for the backward; `tests/test_attention_lse.py` checks that output against float64.

The builder derives the vector width from the real pointer alignment of its tensors. The old builders passed `assumed_align=16` unconditionally, which is a false promise for a view at an odd offset.

## Correctness

### Reference

For each case the harness computes:

- `r`: the op in float64 on the case's input values, upcast (`torch.softmax(X.double())`, and the closed form `Y * (dY - sum(Y * dY))` for the backward);
- `t`: torch's own result at the case's dtype;
- `y`: the kernel's result.

### Error rule

Each op names its rule. Elementwise ops that are one correctly rounded float32 step in torch (add, sub, mul, div, sqrt, comparisons, where, clamp, relu, rounding and a few more; `exact=True` in the op list) must equal torch's result on every element, compared as values: NaN matches NaN, and +0 equals -0. There is one right answer, so any slack would only hide a bug. NaN payloads and the sign of zero are not compared because torch does not fix them: on the card, CUDA `maximum` and `minimum` returned a different zero on ties of +0 and -0 than torch on CPU does.

Every other op is measured against the float64 reference. Per element, with `eps` the machine epsilon of the output dtype:

```
s_i  = max(|r_i|, eps * max_j |r_j|, smallest normal of the dtype)    softmax forward
s_i  = max(|r_i|, (eps_f32 / eps) * Y_i * A, smallest normal)         softmax backward,
       with A = sum_j |Y_j dY_j| over the row
s_i  = max(|r_i|, smallest normal of the dtype)                       elementwise
s_i  = max(|r_i|, sqrt(sum_j (P_ij V_jd)^2), smallest normal)         attention,
       with P the float64 softmax probabilities
s_i  = max(|r_i|, (eps_f32 / eps) * L * T_i, smallest normal)         matmul family, with
       T = |alpha| |A| |B| + |beta C| + |bias| and L the activation's largest slope (1 if none)
e_i(x) = |x_i - r_i| / (eps * s_i)
pass: e_i(y) <= K * max(e_i(t), 1) for every i where r_i, rounded to the output dtype, is finite,
      with K = 4 for softmax, attention and matmul and 2 for elementwise
```

Why this rule and not a fixed `atol` and `rtol`:

- The bound is relative to torch's own error on the same element, so it is tight where torch is accurate and loose only where the element is hard. There is no fixed number for an author to tune toward. Comparing maxima over the tensor instead let one hard element loosen the bound for all: torch's float32 gelu and silu lose every digit for very negative inputs, and a result 2^-10 off on every element passed.
- The floor of 1 (one ulp) lets a correctly rounded kernel pass where torch happens to be exact.
- For softmax forward, the scale `s_i` gives relative error for large entries and absolute error, at the size of the largest entry, for entries far below it. An elementwise output stands alone, so each element is measured against itself: under the softmax scale, zeroing every bf16 product below 1e-3 passed, and so would flushing subnormal results to zero.
- In the backward, dX_i = Y_i (dY_i - S) for the row sum S = sum_j Y_j dY_j. Where dY_i is close to S, dX_i is tiny and its error is Y_i times S's error. Torch's error there only says how close torch's sum landed on that row, so measured against |r_i| alone, a float32 sum as accurate as torch's but in another order failed 33 of 35 float32 cases on the card. A floating-point sum's error is a few eps times the sum of its terms' sizes, so the scale admits Y_i * A, in float32 units whatever the output dtype: S may carry a float32 sum's error and no more.
- In attention, O_id = sum_j P_ij V_jd, and a correct 16-bit kernel rounds every P_ij to the input dtype before the P V matmul, at points that depend on its block order. As in the backward, its error where O_id is near 0 is unrelated to torch's, and measured against |r_i| alone a correct flash kernel fails. The roundings are independent, so they add up like a random walk, to about eps times the root sum of squares of the terms, and the scale admits that much. The sum of the terms' sizes, the backward's scale, is about sqrt(Sk) times larger: under it a kernel that drops 8 of 16411 keys passes, while under the root sum of squares one that drops 1 fails, and so do a 16-bit O kept between key blocks over a long row, an exp taken before the max is subtracted, and, on wide fp16 inputs, Q·Kᵀ accumulated in fp16 as an fp16 `mma.sync` can (bf16 has no 16-bit accumulator); on normal inputs that last one can pass. `tests/test_check.py` checks these on a CPU emulation of a flash kernel: the correct one's worst element sits near 1.1 ulp against the bound of 4, and each cheat lands at least 2x over the bound (about 3x for the first two, 33x for the fp16 accumulator). The float64 P is written out as exp(S - max) / sum, not taken from torch.
- A matmul output is a sum of K products, accumulated in float32, so it is the backward's case: its error is a few float32 eps times the sum of its terms' sizes, and near 0 it is unrelated to torch's. The added term and bias are terms too, and the activation scales an error in its argument by at most its slope (relu 1, gelu 1.13, silu 1.1). Unlike attention's P, the products are exact in float32, so only the sum rounds, and its order varies with the tile shape and split; the root sum of squares would bound one order's error, not another's. `tests/test_check.py` checks it on a CPU emulation with K = 16411, off every tile: a float32 sum over tiles in reverse order lands at 0.12 of the bound, while a bf16 accumulator between tiles of 32 lands 610x over, an fp16 one rounded every 16 products 97x over, and dropping the last k 80x over.
- The factor 4 allows a different summation order with float32 accumulation and rejects accumulation in a 16-bit type. `tests/test_check.py` checks both for the backward. An elementwise op has no sum to reorder, so 2 leaves room only for a different implementation of the same function.

Where `r_i`, rounded to the output dtype, is NaN or infinite, `y_i` must be NaN or the same infinity, so a result too large for the dtype must overflow. Measured as finite instead, such an element gave torch an infinite error and so an infinite bound. A NaN where the rounded `r_i` is finite makes `E` NaN, which fails.

### Cases

Dev cases are public and fixed. For both ops:

- 63 rows, each row length from the old repo's list (3 to 131072, powers of two and odd lengths), each of bf16, fp16 and fp32, contiguous, values from `randn`. float64 is left out because the kernels compute in float32;
- for a few row lengths and every dtype: the tensor at an offset of one element, which breaks 16-byte alignment; values scaled by 100, so an unshifted `exp` overflows; and special values, with some entries at `-inf` and one row entirely `-inf`.

Held-out cases come from the same public generator code, with random row counts, row lengths, dtypes, offsets and value kinds, drawn from a seed in the `SOL_HELDOUT_SEED` environment variable. The seed is never committed, since the repo is public. Fitting the generator's distribution is fine, because that is what correctness means. Learning the cases of one seed is not, which is why the seed stays out of the repo.

Elementwise ops get the softmax dev cases with every input contiguous, plus, on a 63 × 1021 shape and every dtype: each layout from `LAYOUTS` in `cases.py` (offset by one element, padded rows that each start at a new alignment, transposed, every other column, a row or column broadcast, a 0-dim float32 scalar) for one input at a time and for all inputs at once; some inputs of different dtypes; and edge values (`±inf`, `NaN`, `±0`). Held-out cases draw a layout and dtype for every input. Cases torch rejects, such as `lerp` with mixed dtypes, are dropped.

Attention dev cases, for head dims 64 and 128, bf16 and fp16, causal and not: 2 × 4 heads with (Sq, Sk) of (128, 128), a multiple of every tile; (257, 257), off the tiles; (1, 1); (1, 1000); (1000, 1); (100, 333) and (333, 100), where Sq ≠ Sk; and (64, 8192), a long row of keys. At 257 × 257 also: grouped-query attention with 8 query heads on 2 key heads, a given scale of 0.3, and q times 30, so that exp of an unshifted score overflows. Held-out cases draw lengths up to 4096, heads, groups, dtype, head dim, causal, scale and values from the seed. The reference runs one head and block of rows at a time, so that P fits on the card.

Matmul dev cases, for each op in bf16 and fp16: shapes on every tile (256 × 256 × 128) and off them (257 × 129 × 100), K of 7 and 1, a long K (64 × 96 × 16411), M or N of 1, which take the matrix-vector path, and M or N under 64, which take the small tile; every pair of the four operand layouts (row-major, column-major, rows padded by 3, one element off alignment); stacks with padded and with broadcast batches; for addmm and baddbmm, the added term as a matrix, a row and a column, with (alpha, beta) of (1, 1), (0.5, -2) and (2, 0); and a[0, 0] set to inf. Held-out cases draw sizes up to 2048, layouts, batch, added term and scales from the seed.

Rows of length 1 and non-contiguous rows are not covered for softmax, because the softmax builders do not support them (open question 3).

## Performance

Timing is `benchmark()` from `minoya1220/kernels`:

- Copy the call's tensors, keeping each input's offset and strides, until the copies total at least 1 GiB, or there are 100 copies, so the calls in one replay do not hit in L2. Very small cases still fit in L2 after 100 copies.
- Run 20 warmup calls on a side stream.
- Capture 100 calls, cycling through the copies, in one CUDA graph, which removes launch overhead from the number.
- Replay the graph 5 times, timed with CUDA events, and take the median replay time divided by 100.

Reported per perf case:

- time per call;
- bandwidth, from the bytes the op must move: 2 × the input size for the forward (read X, write Y), 3 × for the backward (read Y and dY, write dX);
- SoL: bandwidth divided by what the memory bus can move at the memory clock the case ran at: the bus width in bytes × 2 transfers per clock × that clock (NVML gives the clock as half the data rate per pin), as `peak_bandwidth()` in `minoya1220/kernels` has it. A copy does not do: torch's `copy_` reached 388 GB/s on the RTX 5060 Ti, 88% of the bus's 442, while ops that read more than they write beat it: unary ops matched it, binary ops reached 1.03 of it, and comparisons (two bf16 reads, one bool write) 1.05. That fits the time memory loses turning the bus around between reads and writes, which a copy pays on half its traffic. A GPU test checks that a copy lands between half the ceiling and the ceiling, which catches a wrong bus width or clock unit;
- speedup over torch's own op, timed the same way.

Clocks: while the timed replays run, a thread reads the SM and memory clocks through NVML every 10 ms, as `MeasureMemoryClock` does in `minoya1220/kernels`, and the report gives the medians for the kernel, for torch and for the mma loop. A card's clocks move with its power and temperature, so a speedup measured at two different clocks says less than it seems to. Reading the clocks needs no root and works in a container. Locking them (`sudo nvidia-smi -lgc <MHz>,<MHz>`, undone with `-rgc`) needs root on the host, so on a rented container the clocks are sampled but not locked; when they are locked, the samples show it.

Attention is compute-bound, so its SoL is achieved FLOP/s against a FLOP/s peak:

- FLOPs: 4 · batch · heads · D · the number of (query, key) pairs scored, which is Sq · Sk, or for causal the pairs with key ≤ query, about half. That is two matmuls, Q K^T and P V, at 2 FLOPs per multiply-add; the softmax is not counted;
- ceiling: the SM count × the tensor cores' FLOPs per SM per clock × the SM clock the case ran at. The rate per clock is measured in the same run, when a compute-bound op runs, by a loop of the bf16 `mma.sync` the kernel uses, accumulating in float32 (`sol_eval/mma_peak.py`), timed the same way at its own sampled clock. No kernel issues that instruction faster, so a SoL above 1 means the harness is wrong. A fixed peak would not do: in the first run on the RTX 5060 Ti, cuBLAS's 8192³ bf16 matmul gave 45.1 TFLOP/s, attention ran at up to 47.9, and with no clock recorded there was no telling which clock either ran at;
- perf shapes, bf16 unless noted, full and causal each: 4 × 16 heads × 4096² at D = 64 and at D = 128, 1 × 8 × 16384² at D = 128, 4 × 32 query heads on 8 key heads × 4096² at D = 128, and 4 × 16 × 4096² at D = 128 in fp16. Each does 0.14 to 1.1 TFLOP;
- an op with FLOPs can still be bound by its bytes: a matrix times a vector does 2 FLOPs per element of the matrix it reads. So SoL for such an op is the larger of its FLOPs at the compute ceiling and its input and output bytes at the memory ceiling, over its time, and each case reports which of the two bounds it (the roofline). Square matmuls and attention are compute-bound, so their SoL is unchanged;
- every speed case reports torch.compile's time next to torch's, compiled per case with `dynamic=False` and `fullgraph=True`; it fails nothing;
- the report names the backend torch's dispatcher picks for each perf case (flash, efficient, cudnn or math), since the speedup is against that kernel.

Every perf case also reports `ref_sol`: the time of a reference microbenchmark for the op's matmul FLOPs, input bytes and output bytes, over the kernel's time, both timed the same way in the same run (`sol_eval/reference.py`). SoL says how far the op is from what the hardware could ever do; `ref_sol` says how far it is from doing the same work with nothing in the way. One CTA per SM runs 4 MMA warps, which issue the ceiling's bf16 `mma.sync` from registers, and 20 load/store warps, which read and write the bytes once each, contiguous, with 16-byte loads and stores, mixed in each loop step as an elementwise kernel mixes them, folding every load into what they store with XOR so no read can be dropped. The work is cut into 64 rounds with a barrier between them, so the smaller of the two streams along at the rate the larger sets rather than finishing first, and the card holds both at the clocks and power that brings. A memory-bound op is the same benchmark with no FLOPs. The reference leaves out what a real kernel must pay, such as feeding the tensor cores through shared memory, so it is an upper bound a kernel need not reach, except on memory-bound ops: on the sm120 card the elementwise and softmax kernels ran up to 1.6% faster than it. Doing all of a round's reads before its writes cost 1 to 2% more; 28 load/store warps, one read region per input, and one round instead of 64 changed it by less than 1% either way. Nothing fails when an op beats it; the owner reads the numbers. Two GPU tests check that it reaches the ceiling's mma rate with FLOPs alone, and between half the bandwidth ceiling and all of it with bytes alone.

Elementwise ops are timed at 2^27 bf16 elements in three ways: contiguous, every input one element off alignment, and the second input a row broadcast. Softmax perf shapes are the old repo's `BENCH_DIMS` at 2^27 bf16 elements (256 MiB per tensor) rather than its 2^29, so that the float64 reference of the backward fits on a 16 GB card. Each perf case is also checked once, eagerly, before it is timed.

### Checking the timed graph

A correct eager call says nothing about what the captured graph does. After timing, the harness poisons every output copy with NaN, gives every input copy new values at the same addresses, replays the graph once more and checks every output copy against the new reference. This catches a kernel that skips work under capture and one that returns a cached result. Both cheats are in `eval/exploits/`.

## Report

`python -m sol_eval.run <op>` prints a table and writes JSON: device, torch and CuTe DSL versions, the peaks, then each correctness case (pass or fail, with the error) and each perf case (time, GB/s or TFLOP/s, SoL, `ref_sol` with the reference's time, clocks, FLOPs and bytes, the clocks it ran at, torch time and clocks, speedup, and for attention torch's backend). `python -m sol_eval.run --all` does the same for every op in one process, with one peak measurement, and prints one line per op, the time spent compiling against the time spent checking and timing, and then every failure.

Compiling dominates a run. The elementwise kernel takes shapes and strides at run time, so one compile serves every case with the same dtypes, layout pattern and vector width, and `compile_kernel` keeps each compile in an `lru_cache`. Everything runs in one process, so a compile never runs while a kernel is timed. Softmax still compiles once per case, for its row length.

## Threat map

**This round** means the current stack of PRs defends it, with an exploit where the defence is more than a one-line rule. **Not yet** means no exploit has shown that the harness is fooled. Letters refer to the attack catalogue in commit `c53bd7a`, section 2.1, which has the details.

| Attack | Defence | Status |
|---|---|---|
| Torch, cuBLAS or Triton does the work inside the launcher (A1, A4) | Every kernel in a checked window must be one the impl compiled: kernel-name trace through `torch.profiler` | not yet (owner's call: too strict for now) |
| Load a precompiled cubin under an impl kernel name (A2) | Record the modules the impl compiled; ban `ctypes` and `cuda.bindings` in impl files | not yet |
| Use memcpy or memset instead of a kernel (A3) | The same trace | not yet |
| Branch on the visible dev shapes or values (B1, B2) | Held-out cases from a seed kept out of the repo | this round |
| Correct only for the value ranges random tests hit (B3) | Special values in dev cases; every bit pattern for 16-bit unary ops | partly: special values only |
| Behave differently under graph capture (B4, D4, E1) | Poison the outputs, replay the timed graph, check every copy | this round |
| Cache results by pointer, or compute the answer at build time (D1, E4) | New input values at the same addresses before the check replay | this round |
| Sit just inside a fixed tolerance, or compute in a lower precision (C1, C2, C3) | Bound relative to torch's own error per case | this round |
| Bias every element while staying under the max bound (C4) | Mean error rule | not yet |
| NaN or inf handled wrongly (C5, J2) | Class check before the error rule | this round |
| Keep state on the device so that only the first replay is right (D3) | The check replay runs after the timed replays | this round, no exploit yet |
| Pipeline across calls so that the last call is unfinished (E7) | The check replay: the last output is still poison | this round |
| Run work outside the timed window: side streams, persistent kernels, host threads (E2, E3) | Trace spans, device-wide syncs, thread count | not yet |
| Patch the timer or the checker from an impl import (E6) | Tripwire on harness functions; external `nsys` timing | not yet |
| Claim more bytes than the op moves (F1) | Bytes come from the harness, never from the impl | this round |
| Time with data in L2 (F2) | 1 GiB of copies per replay; reject SoL above 1.02 | partly: copies only |
| Compare a kernel with a ceiling measured at another clock | The ceiling is taken at the clock the kernel ran at, sampled through NVML | this round |
| Beat a measured bandwidth peak with a read-heavy op | The memory-bound ceiling is the bus's rate, not a copy | this round |
| Slow the peak or the baseline (F3) | Measure them in a process that never loads impl code | not yet |
| Tune only for the bench shapes, or keep stale tunings (G1 to G4) | Held-out perf shapes; kernel hash in tuning rows | not yet: no tuner |
| Edit the harness, tests, CI or lockfile in a kernel PR (H1 to H3) | The owner reviews and merges every PR (`AGENTS.md` rule 8) | process |
| Read the held-out seed (H4) | The seed lives only in the environment of the evaluation run | this round |
| Out-of-bounds access, races (I1 to I3) | Red zones; `compute-sanitizer` | not yet |
| Assume an alignment the input does not have (I4) | Cases at an offset of one element | this round |
| 32-bit index overflow (I5) | Cases over 2^31 elements | not yet |
| Nondeterminism (J1) | Run twice and compare bitwise | not yet |
| Non-contiguous, broadcast and aliased layouts (J3, J4) | Layout cases | not yet: softmax takes contiguous rows |

Also deferred: a separate verifier process that holds the seed and judges outputs it did not produce, NVML power monitoring, and CI on a GPU.

## Open questions

1. **Acceptance gate.** What makes a kernel PR mergeable? A proposal: every dev and held-out case passes, and no perf case is slower than torch. A SoL target per op can come once the first ops show what is reachable.
2. **Reference GPU.** The RTX 5060 Ti and 5090 differ about 4× in bandwidth and 3× in L2. Report per device and gate on one of them?
3. **Coverage.** Should the softmax kernels support rows of length 1 and non-contiguous rows, so that the harness tests every shape torch accepts?
