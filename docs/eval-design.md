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

Elementwise ops share one builder, `elementwise_builder(f, *inputs, out_like=, common_dtype=)`. `sol_kernels/elementwise_ops.py` lists the ops as data: name, arity, `f` and the torch call to match. The kernel converts each input to the common dtype, as torch does, then to the compute type: float32 for bf16 and fp16, and the common dtype itself for float32, float64, the integer types and bool. `f` takes and returns compute-type values, and the result is converted to the output dtype. Conversions follow torch's `static_cast_with_inter_type`: a float goes to uint8 through int64, an integer or float64 goes to bf16 or fp16 through float32, and any value goes to bool as `x != 0`. A float outside an integer type's range, NaN and inf included, has no defined conversion in C++. The check still compares those elements exactly with torch's CUDA result, which is what code that calls torch gets on that card: a kernel that converts another way fails there, and the edge and wide cases decide whether it does. Leaving them out of the check would leave those casts unchecked. Run on meta tensors, the torch call gives the output's shape, strides and dtype (`out_like`), so the output is laid out as torch lays it out. The elementwise kernel is compiled per dtype, layout pattern and vector width, and takes shapes, strides and addresses at run time. It finds each row's alignment at run time and peels the unaligned head and tail of a row inside the same kernel.

Reductions share a second builder, `reduction_builder(op, *inputs, dims=, outs_like=, params=)`. `sol_kernels/reduction_ops.py` lists them as data: the parts of a float32 or int32 state, its identity, how one element is folded in, how two states merge, how a state becomes the stored values, and the torch call to match, which gives the outputs' layout on meta tensors. Softmax and its backward, `layer_norm` and `rms_norm` are reductions with an epilogue that writes a full-size output from each row's finished state. A reduction op's call takes `dim` and `keepdim` (and `correction` for `var` and `std`), which the harness passes as the case's options to the builder, both torch calls, the reference and the sum sizes.

The builder derives the vector width from the real pointer alignment of its tensors. The old builders passed `assumed_align=16` unconditionally, which is a false promise for a view at an odd offset.

## Correctness

### Reference

For each case the harness computes:

- `r`: the op in float64 on the case's input values, upcast (`torch.softmax(X.double())`, and the closed form `Y * (dY - sum(Y * dY))` for the backward). An elementwise op's inputs are first converted to the output's dtype, as torch converts them before computing: an int64 too large for fp16 is inf in both;
- `t`: torch's own result at the case's dtype;
- `y`: the kernel's result.

### Error rule

Each op names its rule. Elementwise ops that are one correctly rounded step in torch (add, sub, mul, div, sqrt, comparisons, where, clamp, relu, rounding, casts, bitwise ops, the piecewise-linear backward ops and a few more; `exact=True` in the op list) must equal torch's result on every element, compared as values: NaN matches NaN, and +0 equals -0. There is one right answer, so any slack would only hide a bug. NaN payloads and the sign of zero are not compared because torch does not fix them: on the card, CUDA `maximum` and `minimum` returned a different zero on ties of +0 and -0 than torch on CPU does. An integer or bool result is compared the same way whatever the op's rule, because it has one right answer.

Every other op is measured against the float64 reference. Per element, with `eps` the machine epsilon of the output dtype:

```
s_i  = max(|r_i|, eps * max_j |r_j|, smallest normal of the dtype)    softmax forward
s_i  = max(|r_i|, (eps_f32 / eps) * Y_i * A, smallest normal)         softmax backward,
       with A = sum_j |Y_j dY_j| over the row
s_i  = max(|r_i|, smallest normal of the dtype)                       elementwise
e_i(x) = |x_i - r_i| / (eps * s_i)
pass: e_i(y) <= K * max(e_i(t), 1) for every i where r_i, rounded to the output dtype, is finite,
      with K = 4 for softmax and 2 for elementwise
s_i  = max(|r_i|, (eps_f32 / eps) * A_i, smallest normal)            sum, mean, var, std, norm 1 and 2,
       with A_i the sum size of output i below                       logsumexp, layer_norm, rms_norm
```

For a float64 output the reference is torch's own float64 result, since there is nothing more precise to compare with. Then `e_i(t) = 0`, the floor of one unit applies, and the rule allows 2. On the card the kernels' float64 results match torch's CUDA float64 results to 0 ulp on 50 of 51 ops and to 1 ulp on hypot, so they pass by 2x, and the same formulas in float32 miss by 10^8 (`tests/test_check.py`, on the GPU). CPU torch's float64 math is no guide here: against it the kernels' formulas reached 0.98 of the bound, but the harness compares with CUDA torch.

Why this rule and not a fixed `atol` and `rtol`:

- The bound is relative to torch's own error on the same element, so it is tight where torch is accurate and loose only where the element is hard. There is no fixed number for an author to tune toward. Comparing maxima over the tensor instead let one hard element loosen the bound for all: torch's float32 gelu and silu lose every digit for very negative inputs, and a result 2^-10 off on every element passed.
- The floor of 1 (one ulp) lets a correctly rounded kernel pass where torch happens to be exact. Where torch gives NaN or inf and the reference is finite, `e_i(t)` is taken as 1, so the bound there is K units: torch's CUDA rms_norm returns NaN on rows that hold an inf, where the closed form is finite.
- For softmax forward, the scale `s_i` gives relative error for large entries and absolute error, at the size of the largest entry, for entries far below it. An elementwise output stands alone, so each element is measured against itself: under the softmax scale, zeroing every bf16 product below 1e-3 passed, and so would flushing subnormal results to zero.
- In the backward, dX_i = Y_i (dY_i - S) for the row sum S = sum_j Y_j dY_j. Where dY_i is close to S, dX_i is tiny and its error is Y_i times S's error. Torch's error there only says how close torch's sum landed on that row, so measured against |r_i| alone, a float32 sum as accurate as torch's but in another order failed 33 of 35 float32 cases on the card. A floating-point sum's error is a few eps times the sum of its terms' sizes, so the scale admits Y_i * A, in float32 units whatever the output dtype: S may carry a float32 sum's error and no more.
- The factor 4 allows a different summation order with float32 accumulation and rejects accumulation in a 16-bit type. `tests/test_check.py` checks both for the backward. An elementwise op has no sum to reorder, so 2 leaves room only for a different implementation of the same function. `tests/test_check.py` checks each op of this rule computed step by step as the kernels compute it: in float32 it passes, and with every step rounded to bf16 it fails by 3x or more on fp16 and float32 cases. Steps in the output's own 16-bit type are not caught on plain values: on bf16 inputs such a kernel stays within 0.64 of the bound, since the output's own rounding is already half an ulp, and on fp16 inputs it fails only where wide values push a step out of fp16's range (sigmoid, silu, softplus, sigmoid_backward), not for selu, hypot or logit_backward. No per-element K separates the two on bf16, so rule 8 of `docs/precision.md` fails a 16-bit output where more than 1% of the elements differ from torch: a correct kernel differs on at most 0.018%, that cheat on at least 11.3% (`tests/test_check.py` checks it on CPU torch for five ops).
- Reductions follow the backward: a float sum in another order than torch's is not wrong, so each float output is measured against the size of the terms it sums, in float32 units, and K is 4 (`sum_scaled`). The sum size A of an output is the error a sum of float32 roundings of its terms could put there, carried through the rest of its formula: `sum(|x|)` for sum, `mean(|x|)` for mean, `norm` itself for norm 1, `norm / 2` for norm 2 (the square root halves a relative error), and 1 for logsumexp (log of a sum s moves by s's relative error). For var it is `(sum (x - m)^2 + 2 mean|x| sum |x - m|) / (n - correction)`: besides the squares, each deviation carries the error of the mean, which Welford's update and the merge of partial states both make. For std it is var's divided by `2 std`. For layer_norm, with `rstd = (v + eps)^-1/2`, an output gets `|w| rstd mean|x|` from the mean's error and `|out - b| A_var / (2 (v + eps))` from the variance's; rms_norm likewise with the mean of squares. `REDUCTION_SUM_SIZES` in `ops.py` holds the formulas. The bound admits float32 sums whose serial chains are short and whose partial sums merge in a tree, as torch's and these kernels' do (each thread keeps one state per element of its vector window). One long serial chain of positive terms does not pass: on CPU, a sum of 2^20 values in [0, 1) folded into 4096 chains and then added left to right was 10 units off. `tests/test_check.py` checks that a float32 sum in another order passes where torch's error on each row alone would fail it, that a bf16 accumulation fails, and that a variance taken as E[x^2] - E[x]^2 fails on values with a mean far from 0.
- The reductions that pick an element or compare (`amax`, `amin`, `max` and `min` with their indices, `argmax`, `argmin`, `norm` with p = inf, `all`, `any`) are exact. Indices must equal torch's: on ties torch returns the first index along the reduced dims in row-major order, NaN counts as larger than any number for max and smaller for min (so the first NaN wins), and +0 and -0 tie, so the first of them wins. `max` and `min` return that element's value, which then fixes the sign of a zero result.

Where `r_i`, rounded to the output dtype, is NaN or infinite, `y_i` must be NaN or the same infinity, so a result too large for the dtype must overflow. Measured as finite instead, such an element gave torch an infinite error and so an infinite bound. A NaN where the rounded `r_i` is finite makes `E` NaN, which fails.

### Cases

Dev cases are public and fixed. For both ops:

- 63 rows, each row length from the old repo's list (3 to 131072, powers of two and odd lengths), each of bf16, fp16 and fp32, contiguous, values from `randn`. float64 is left out because the kernels compute in float32;
- for a few row lengths and every dtype: the tensor at an offset of one element, which breaks 16-byte alignment; values scaled by 100, so an unshifted `exp` overflows; and special values, with some entries at `-inf` and one row entirely `-inf`. Softmax forward also gets, for the same lengths and dtypes, rows with some entries at `+inf` and no NaN, where torch and the formula give NaN over the whole row.

Held-out cases come from the same public generator code, with random row counts, row lengths, dtypes, offsets and value kinds, drawn from a seed. The owner set the seed to 4 for every run; `SOL_HELDOUT_SEED` can give another. Fitting the generator's distribution is fine, because that is what correctness means. Learning the cases of one seed is not. With the seed public, the held-out cases still catch a kernel tuned to the dev shapes, but not one tuned to seed 4's cases; a reviewer catches that, or a run with another seed.

Elementwise ops get the softmax dev cases with every input contiguous, less the power-of-two row lengths other than 128 and 131072 (such a row divides into whole vectors; a kernel may take another path for it, which the shortest and the longest, and the 4096 of the speed cases, still reach), plus the same in float64, uint8, int8, int16, int32, int64 and bool for a few row lengths, contiguous and offset by one element, with integers drawn from -70 to 70 or, for wide values, from the dtype's whole range. Then, on a 63 × 1021 shape: edge values (`±inf`, `NaN`, `±0`) in every dtype; values below the smallest normal number in every float dtype, which a kernel that flushes subnormals to zero fails (`tests/test_check.py`); each layout from `LAYOUTS` in `cases.py` (offset by one element, padded rows that each start at a new alignment, transposed, every other column, a row or column broadcast, a 0-dim float32 scalar) on each input alone and on all inputs at once, in one dtype of each size (uint8, bf16, float32, float64) and bool, since addressing depends on the element's size more than on what it holds; and some inputs of different dtypes, two with edge values (bf16 beside int8, fp16 beside int64), where an integer's limits meet a float's inf and NaN. Held-out cases draw a layout and dtype for every input. Cases torch rejects, such as `lerp` with mixed dtypes or `bitwise_and` of floats, are dropped: each case runs once in torch on a 2 × 3 CPU tensor, since meta tensors do not check dtypes.

The softmax cases have no rows of length 1 and no non-contiguous rows. Softmax now runs on the reduction builder, which takes both, and the reduction cases cover them for the builder (open question 3).

Reduction ops get one family of cases (`reduction_dev_cases` in `cases.py`), on every float dtype: one dim reduced, innermost (rows of every length in the softmax list) and outermost (columns); keepdim; two dims that do not merge; every dim; the split path, with a few rows of 2^20 + 3 or a column of that length, and 2^22 elements reduced to one; length-1 dims and a 0-dim input; empty reductions and an empty output; each layout in `REDUCTION_LAYOUTS` (offset, padded, transposed, every other element) with the inner and the outer dim reduced; values scaled by 100, special (`-inf`), edge (`±inf`, `NaN`, `±0`), small integers with many ties, and a mean of 1000; and correction 0 and 2 for var and std. `all` and `any` also get bool inputs. Cases torch rejects, such as `amax` over an empty dim or `max` over two dims, are dropped per op. Held-out cases draw a rank, a shape, the dims, keepdim, a layout, values and a correction. `layer_norm` and `rms_norm` take the softmax cases and rows with a mean of 1000 (`norm_dev_cases`; about one held-out case in four is shifted the same way), normalizing each row with a weight (and a bias) of its length. Without the shifted rows, a layer_norm whose variance is E[x^2] - E[x]^2 passed every case. Their float64 reference is the closed form (the mean of x, the mean of (x - mean)^2 or of x^2, then rstd), not torch's own kernels: those take the mean from Welford's update, which turns NaN at the first inf in an order that differs between CPU and CUDA, so on rows that hold `-inf` the reference would depend on torch's order. The layer_norm kernel likewise takes its mean from the plain sum.

## Performance

Timing is `benchmark()` from `minoya1220/kernels`:

- Copy the call's tensors, keeping each input's offset and strides, until the copies total at least 1 GiB, or there are 100 copies, so the calls in one replay do not hit in L2. Very small cases still fit in L2 after 100 copies.
- Run 20 warmup calls on a side stream.
- Capture 100 calls, cycling through the copies, in one CUDA graph, which removes launch overhead from the number.
- Replay the graph 5 times, timed with CUDA events, and take the median replay time divided by 100.

Reported per perf case:

- time per call;
- bandwidth, from the bytes the op must move: 2 × the input size for the forward (read X, write Y), 3 × for the backward (read Y and dY, write dX);
- SoL: bandwidth divided by the card's published memory bandwidth, from `sol_eval/cards.py` (448 GB/s on the RTX 5060 Ti). No kernel reaches 1.0;
- the measured reference and the fraction of it reached. The reference is a stream kernel in `sol_eval/stream.py` that only moves bytes, about 1 GiB of them, reading and writing in the op's own ratio (the inputs' bytes to the outputs' bytes), with the reads and writes interleaved, timed the same way. A copy is not the right reference for every op: DRAM loses time turning the bus around between reads and writes, so a reduction, which reads 256 MiB and writes at most 64 KiB, beat torch's copy by up to 10%. Each op is compared against a stream with its own ratio. The stream is timed with blocks of 1, 2, 4 and 16 steps of 32 KiB, and the fastest counts: with 16-step blocks only, the 1:1 and 2:1 streams lost 1% and 0.6% to torch's copy and add on the card, so plain kernels reached 1.01 to 1.03 of the reference; with the fastest length they reach at most 1.02. `python -m sol_eval.stream` prints the stream against torch's sum, copy and add. The reference is not a ceiling, as the owner set it: a value above 1.00 means the op beat the reference, nothing more. It is never called SoL or a ceiling;
- speedup over torch's own op, timed the same way;
- for comparison only, and on the speed cases with every input contiguous only, torch's call under `torch.compile(dynamic=False, fullgraph=True)`, compiled afresh for the case, warmed up and timed the same way. The compile is not timed, and a compile error is reported and fails nothing.

Reductions are timed at 2^27 bf16 elements as 2^15 rows of 2^12, 16 rows of 2^23 (the split path), 2^15 columns of 2^12 and one sum of everything; the bytes moved are the input and every output. Elementwise ops are timed at 2^27 bf16 elements in three ways: contiguous, every input one element off alignment, and the second input a row broadcast. Softmax perf shapes are the old repo's `BENCH_DIMS` at 2^27 bf16 elements (256 MiB per tensor) rather than its 2^29, so that the float64 reference of the backward fits on a 16 GB card. Each perf case is also checked once, eagerly, before it is timed.

### What SoL is measured against

The owner set these rules. Bandwidth SoL is against the card's published memory bandwidth, never a measured or sampled memory clock: the figure is the same on every card of a model and cannot move with a clock reading, and a card that runs below it shows a lower SoL, which is the honest result. Compute SoL is against the clock the kernel actually ran at: SMs × the dense FLOPs one SM does per clock on the exact instruction the kernel uses × the mean SM clock, sampled from NVML every 10 ms while the kernel is timed. For bf16 inputs with fp32 accumulation that is 512 FLOPs per SM per clock, from NVIDIA's published bf16 fp32-accumulate rates (never the fp16-accumulate or sparse figures that spec sheets often lead with). A kernel that makes the card throttle gets a lower limit, so compute SoL measures how well it uses the clock it got; the table prints the sampled clock beside compute SoL so that a low clock shows. The figures live in one per-card table, `sol_eval/cards.py`, each with its source. A card with no entry stops the run with an error that names it. A measured stream is reported as the reference, never as SoL or a ceiling.

This rule lives here rather than in `docs/precision.md` because that document decides whether a result is accurate enough, and this one defines how a run is timed and scored.

### Checking the timed graph

A correct eager call says nothing about what the captured graph does. After timing, the harness poisons every output copy (NaN for floats, the complement of torch's result for indices and bools), gives every input copy new values at the same addresses, replays the graph once more and checks every output copy against the new reference. This catches a kernel that skips work under capture and one that returns a cached result. Both cheats are in `eval/exploits/`.

## Report

`python -m sol_eval.run <op>` prints a table and writes JSON: device, torch and CuTe DSL versions, the published bandwidth and the measured copy, then each correctness case (pass or fail, with the error) and each perf case (time, GB/s, SoL, the matched reference and the fraction of it, torch time, speedup, `torch.compile` time). `python -m sol_eval.run --all` does the same for every op in one process, measuring each reference once per read/write ratio, and prints one line per op (cases passed, SoL, the fraction of the reference, speedup over torch and over `torch.compile`), the time spent compiling, in `torch.compile` and checking and timing, and then every failure.

`--all --jobs N` checks the correctness cases of N ops at once, each op in a worker process, and gives the same report. The default is 4; `--jobs 1` runs one op at a time, correctness then speed. On the card at b1a9738, four jobs cut `--all` from 2842 s to 1787 s, and no speed case's SoL moved more than 0.81 percent. Once every worker has exited, the main process runs every speed case, one after another, as one job does. A speed case alone can take nearly all of a 16 GiB card (15.5 GiB at 8ac3ce2), so nothing else fits beside it; and it is timed with no other process on the GPU or a CPU core, which matters because each replay's start event is recorded on an idle stream before the host submits the graph, so a host delayed there, by a busy core, would add its delay to the replay's time. Compiled kernels are cached within each process, by variant (`compile_kernel`), and no two ops share a variant, so a process per op compiles nothing twice. The time line adds up every process's time and then gives the time from start to end. Then two tables give where the time went, by kind of case over every op and for the slowest 15 ops, each split into compiling the kernel, `torch.compile`'s first call, checking (inputs, references and checks) and the timed calls. `report.json` keeps each case's kind and times.

To find where the GPU sits idle, run `--all` under `nsys profile --trace=cuda,nvtx`, export the trace to SQLite and run `python -m sol_eval.gaps` on it. The harness marks each phase of a case (cases, inputs, compile, check, torch.compile, timing, graph check, reference) with an NVTX range named `phase|op|kind`; the script lists the GPU's idle gaps above a threshold, the idle time by what a process was doing, and the longest gaps with each process's phases.

Compiling dominates a run. The elementwise kernel takes shapes and strides at run time, so one compile serves every case with the same dtypes, layout pattern and vector width, and `compile_kernel` keeps each compile in an `lru_cache`. A compile never runs while a kernel is timed: with several jobs, the workers have exited before any speed case runs. Softmax still compiles once per case, for its row length.

## Threat map

**This round** means the current stack of PRs defends it, with an exploit where the defence is more than a one-line rule. **Not yet** means no exploit has shown that the harness is fooled. Letters refer to the attack catalogue in commit `c53bd7a`, section 2.1, which has the details.

| Attack | Defence | Status |
|---|---|---|
| Torch, cuBLAS or Triton does the work inside the launcher (A1, A4) | Every kernel in a checked window must be one the impl compiled: kernel-name trace through `torch.profiler` | not yet (owner's call: too strict for now) |
| Load a precompiled cubin under an impl kernel name (A2) | Record the modules the impl compiled; ban `ctypes` and `cuda.bindings` in impl files | not yet |
| Use memcpy or memset instead of a kernel (A3) | The same trace | not yet |
| Branch on the visible dev shapes or values (B1, B2) | Held-out cases from a seed other than the dev cases' | this round |
| Correct only for the value ranges random tests hit (B3) | Special values in dev cases; every bit pattern for 16-bit unary ops | partly: special values only |
| Behave differently under graph capture (B4, D4, E1) | Poison the outputs, replay the timed graph, check every copy | this round |
| Cache results by pointer, or compute the answer at build time (D1, E4) | New input values at the same addresses before the check replay | this round |
| Sit just inside a fixed tolerance, or compute in bf16 (C1, C2, C3) | Bound relative to torch's own error per case | this round |
| Compute every step in the output's own 16-bit type | Not caught per element on bf16; caught by the share of elements that differ from torch (rule 8) | this round, pending the owner's review |
| Bias every element while staying under the max bound (C4) | Mean error rule | not yet |
| NaN or inf handled wrongly (C5, J2) | Class check before the error rule | this round |
| Keep state on the device so that only the first replay is right (D3) | The check replay runs after the timed replays | this round, no exploit yet |
| Pipeline across calls so that the last call is unfinished (E7) | The check replay: the last output is still poison | this round |
| Run work outside the timed window: side streams, persistent kernels, host threads (E2, E3) | Trace spans, device-wide syncs, thread count | not yet |
| Patch the timer or the checker from an impl import (E6) | Tripwire on harness functions; external `nsys` timing | not yet |
| Claim more bytes than the op moves (F1) | Bytes come from the harness, never from the impl | this round |
| Time with data in L2 (F2) | 1 GiB of copies per replay; reject SoL above 1 | partly: copies only |
| Slow the reference or the baseline (F3) | Measure them in a process that never loads impl code | not yet |
| Tune only for the bench shapes, or keep stale tunings (G1 to G4) | Held-out perf shapes; kernel hash in tuning rows | not yet: no tuner |
| Edit the harness, tests, CI or lockfile in a kernel PR (H1 to H3) | The owner reviews and merges every PR (`AGENTS.md` rule 8) | process |
| Read the held-out seed (H4) | The seed lives only in the environment of the evaluation run | dropped: the owner set the seed to 4 |
| Out-of-bounds access, races (I1 to I3) | Red zones; `compute-sanitizer` | not yet |
| Assume an alignment the input does not have (I4) | Cases at an offset of one element | this round |
| 32-bit index overflow (I5) | Cases over 2^31 elements | not yet |
| Nondeterminism (J1) | Run twice and compare bitwise | not yet |
| Non-contiguous, broadcast and aliased layouts (J3, J4) | Layout cases | elementwise and reductions; not aliasing |

Also deferred: a separate verifier process that holds the seed and judges outputs it did not produce, NVML clock and power monitoring, and CI on a GPU.

## Open questions

1. **Acceptance gate.** What makes a kernel PR mergeable? A proposal: every dev and held-out case passes, and no perf case is slower than torch. A SoL target per op can come once the first ops show what is reachable.
2. **Reference GPU.** The RTX 5060 Ti and 5090 differ about 4× in bandwidth and 3× in L2. Report per device and gate on one of them?
3. **Coverage.** Softmax on the reduction builder takes rows of length 1 and non-contiguous rows. Should its cases cover them too, so that the harness tests every shape torch accepts?
