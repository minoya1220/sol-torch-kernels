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

Reductions share a second builder, `reduction_builder(op, *inputs, dims=, outs_like=, params=)`. `sol_kernels/reduction_ops.py` lists them as data: the parts of a float32 or int32 state, its identity, how one element is folded in, how two states merge, how a state becomes the stored values, and the torch call to match, which gives the outputs' layout on meta tensors. Softmax and its backward, `layer_norm` and `rms_norm` are reductions with an epilogue that writes a full-size output from each row's finished state. A reduction op's call takes `dim` and `keepdim` (and `correction` for `var` and `std`), which the harness passes as the case's options to the builder, both torch calls, the reference and the sum sizes.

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
e_i(x) = |x_i - r_i| / (eps * s_i)
pass: e_i(y) <= K * max(e_i(t), 1) for every i where r_i, rounded to the output dtype, is finite,
      with K = 4 for softmax and 2 for elementwise
s_i  = max(|r_i|, (eps_f32 / eps) * A_i, smallest normal)            sum, mean, var, std, norm 1 and 2,
       with A_i the sum size of output i below                       logsumexp, layer_norm, rms_norm
```

Why this rule and not a fixed `atol` and `rtol`:

- The bound is relative to torch's own error on the same element, so it is tight where torch is accurate and loose only where the element is hard. There is no fixed number for an author to tune toward. Comparing maxima over the tensor instead let one hard element loosen the bound for all: torch's float32 gelu and silu lose every digit for very negative inputs, and a result 2^-10 off on every element passed.
- The floor of 1 (one ulp) lets a correctly rounded kernel pass where torch happens to be exact. Where torch gives NaN or inf and the reference is finite, `e_i(t)` is taken as 1, so the bound there is K units: torch's CUDA rms_norm returns NaN on rows that hold an inf, where the closed form is finite.
- For softmax forward, the scale `s_i` gives relative error for large entries and absolute error, at the size of the largest entry, for entries far below it. An elementwise output stands alone, so each element is measured against itself: under the softmax scale, zeroing every bf16 product below 1e-3 passed, and so would flushing subnormal results to zero.
- In the backward, dX_i = Y_i (dY_i - S) for the row sum S = sum_j Y_j dY_j. Where dY_i is close to S, dX_i is tiny and its error is Y_i times S's error. Torch's error there only says how close torch's sum landed on that row, so measured against |r_i| alone, a float32 sum as accurate as torch's but in another order failed 33 of 35 float32 cases on the card. A floating-point sum's error is a few eps times the sum of its terms' sizes, so the scale admits Y_i * A, in float32 units whatever the output dtype: S may carry a float32 sum's error and no more.
- The factor 4 allows a different summation order with float32 accumulation and rejects accumulation in a 16-bit type. `tests/test_check.py` checks both for the backward. An elementwise op has no sum to reorder, so 2 leaves room only for a different implementation of the same function.
- Reductions follow the backward: a float sum in another order than torch's is not wrong, so each float output is measured against the size of the terms it sums, in float32 units, and K is 4 (`sum_scaled`). The sum size A of an output is the error a sum of float32 roundings of its terms could put there, carried through the rest of its formula: `sum(|x|)` for sum, `mean(|x|)` for mean, `norm` itself for norm 1, `norm / 2` for norm 2 (the square root halves a relative error), and 1 for logsumexp (log of a sum s moves by s's relative error). For var it is `(sum (x - m)^2 + 2 mean|x| sum |x - m|) / (n - correction)`: besides the squares, each deviation carries the error of the mean, which Welford's update and the merge of partial states both make. For std it is var's divided by `2 std`. For layer_norm, with `rstd = (v + eps)^-1/2`, an output gets `|w| rstd mean|x|` from the mean's error and `|out - b| A_var / (2 (v + eps))` from the variance's; rms_norm likewise with the mean of squares. `REDUCTION_SUM_SIZES` in `ops.py` holds the formulas. The bound admits float32 sums whose serial chains are short and whose partial sums merge in a tree, as torch's and these kernels' do (each thread keeps one state per element of its vector window). One long serial chain of positive terms does not pass: on CPU, a sum of 2^20 values in [0, 1) folded into 4096 chains and then added left to right was 10 units off. `tests/test_check.py` checks that a float32 sum in another order passes where torch's error on each row alone would fail it, that a bf16 accumulation fails, and that a variance taken as E[x^2] - E[x]^2 fails on values with a mean far from 0.
- The reductions that pick an element or compare (`amax`, `amin`, `max` and `min` with their indices, `argmax`, `argmin`, `norm` with p = inf, `all`, `any`) are exact. Indices must equal torch's: on ties torch returns the first index along the reduced dims in row-major order, NaN counts as larger than any number for max and smaller for min (so the first NaN wins), and +0 and -0 tie, so the first of them wins. `max` and `min` return that element's value, which then fixes the sign of a zero result.

Where `r_i`, rounded to the output dtype, is NaN or infinite, `y_i` must be NaN or the same infinity, so a result too large for the dtype must overflow. Measured as finite instead, such an element gave torch an infinite error and so an infinite bound. A NaN where the rounded `r_i` is finite makes `E` NaN, which fails.

### Cases

Dev cases are public and fixed. For both ops:

- 63 rows, each row length from the old repo's list (3 to 131072, powers of two and odd lengths), each of bf16, fp16 and fp32, contiguous, values from `randn`. float64 is left out because the kernels compute in float32;
- for a few row lengths and every dtype: the tensor at an offset of one element, which breaks 16-byte alignment; values scaled by 100, so an unshifted `exp` overflows; and special values, with some entries at `-inf` and one row entirely `-inf`. Softmax forward also gets, for the same lengths and dtypes, rows with some entries at `+inf` and no NaN, where torch and the formula give NaN over the whole row.

Held-out cases come from the same public generator code, with random row counts, row lengths, dtypes, offsets and value kinds, drawn from a seed. The owner set the seed to 4 for every run; `SOL_HELDOUT_SEED` can give another. Fitting the generator's distribution is fine, because that is what correctness means. Learning the cases of one seed is not. With the seed public, the held-out cases still catch a kernel tuned to the dev shapes, but not one tuned to seed 4's cases; a reviewer catches that, or a run with another seed.

Elementwise ops get the softmax dev cases with every input contiguous, plus, on a 63 × 1021 shape and every dtype: each layout from `LAYOUTS` in `cases.py` (offset by one element, padded rows that each start at a new alignment, transposed, every other column, a row or column broadcast, a 0-dim float32 scalar) for one input at a time and for all inputs at once; some inputs of different dtypes; and edge values (`±inf`, `NaN`, `±0`). Held-out cases draw a layout and dtype for every input. Cases torch rejects, such as `lerp` with mixed dtypes, are dropped.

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
- speedup over torch's own op, timed the same way.

Reductions are timed at 2^27 bf16 elements as 2^15 rows of 2^12, 16 rows of 2^23 (the split path), 2^15 columns of 2^12 and one sum of everything; the bytes moved are the input and every output. Elementwise ops are timed at 2^27 bf16 elements in three ways: contiguous, every input one element off alignment, and the second input a row broadcast. Softmax perf shapes are the old repo's `BENCH_DIMS` at 2^27 bf16 elements (256 MiB per tensor) rather than its 2^29, so that the float64 reference of the backward fits on a 16 GB card. Each perf case is also checked once, eagerly, before it is timed.

### What SoL is measured against

The owner set these rules. Bandwidth SoL is against the card's published memory bandwidth, never a measured or sampled memory clock: the figure is the same on every card of a model and cannot move with a clock reading, and a card that runs below it shows a lower SoL, which is the honest result. Compute SoL is against the clock the kernel actually ran at: SMs × the dense FLOPs one SM does per clock on the exact instruction the kernel uses × the mean SM clock, sampled from NVML every 10 ms while the kernel is timed. For bf16 inputs with fp32 accumulation that is 512 FLOPs per SM per clock, from NVIDIA's published bf16 fp32-accumulate rates (never the fp16-accumulate or sparse figures that spec sheets often lead with). A kernel that makes the card throttle gets a lower limit, so compute SoL measures how well it uses the clock it got; the table prints the sampled clock beside compute SoL so that a low clock shows. The figures live in one per-card table, `sol_eval/cards.py`, each with its source. A card with no entry stops the run with an error that names it. A measured stream is reported as the reference, never as SoL or a ceiling.

This rule lives here rather than in `docs/precision.md` because that document decides whether a result is accurate enough, and this one defines how a run is timed and scored.

### Checking the timed graph

A correct eager call says nothing about what the captured graph does. After timing, the harness poisons every output copy (NaN for floats, the complement of torch's result for indices and bools), gives every input copy new values at the same addresses, replays the graph once more and checks every output copy against the new reference. This catches a kernel that skips work under capture and one that returns a cached result. Both cheats are in `eval/exploits/`.

## Report

`python -m sol_eval.run <op>` prints a table and writes JSON: device, torch and CuTe DSL versions, the published bandwidth and the measured copy, then each correctness case (pass or fail, with the error) and each perf case (time, GB/s, SoL, the matched reference and the fraction of it, torch time, speedup). `python -m sol_eval.run --all` does the same for every op in one process, measuring each reference once per read/write ratio, and prints one line per op, the time spent compiling against the time spent checking and timing, and then every failure.

Compiling dominates a run. The elementwise kernel takes shapes and strides at run time, so one compile serves every case with the same dtypes, layout pattern and vector width, and `compile_kernel` keeps each compile in an `lru_cache`. Everything runs in one process, so a compile never runs while a kernel is timed. Softmax still compiles once per case, for its row length.

## Kimi Delta Attention

`kda_fwd` is the forward of Kimi Delta Attention (KDA), Eq. 1 of the Kimi Linear paper (arXiv 2510.26692), and `naive_recurrent_kda` in fla 0.6.0. Per batch and head, with a d_k × d_v state S, a gate g ≤ 0 in log space on each key channel, and scale = 1 / sqrt(d_k):

```
S_t = (I - beta_t k_t k_t^T) Diag(exp(g_t)) S_{t-1} + beta_t k_t v_t^T
o_t = scale * S_t^T q_t
```

The builder takes fla's layout, bf16 q, k, v, g of shape (batch, seq, heads, dim), beta (batch, seq, heads) and an optional float32 initial state (batch, heads, dim, dim), and the function writes `out = (o, final state)`. The harness checks each of the two outputs with the op's rule; a failure names the output. `sol_eval/kda.py` holds the op's inputs, reference, scales and cases.

Torch has no KDA, so there is no torch result to measure against. The reference is the recurrence token by token in float64. The rule, `fixed`, bounds each element's error by K = 6 ulp of a scale the op gives:

```
o:      s_i = max(|r_i|, scale * sqrt(sum_k q_k^2 S_t[k, v]^2 + max(sum_k q_k^2 V_t[k, v], sum_j (q . k_j)^2 w_j[v]^2)))   in bf16 ulp
state:  s_i = max(|r_i|, (eps_bf16 / eps_f32) * max(sqrt(mean_k S_T[k, v]^2), W[k, v], sqrt(V[k, v])))   in float32 ulp
pass:   e_i(y) <= K for every i
```

A tensor-core kernel rounds every operand of its products to bf16, the state among them, once per chunk. Each term of o's dot product may then carry one bf16 rounding, and those roundings add up like a random walk to eps times their root sum of squares. The delta rule and the decay mix a state column's elements, so the state's rounding errors spread across a column and stop growing at about the size of a typical element of that column. That fails under strong decay, where each write mostly cancels what it replaces and old writes decay away, so the final state is far smaller than the writes that made it, each of which was rounded at its own size; it is why a sum's error grows with |a| + |b| and not |a + b|. So the scale is also at least W[k, v], the largest write to that element, each write shrunk by every later gate: token t writes beta_t k_t[k] (v_t[v] - (k_t^T S)[v]), of size beta_t |k_t[k]| w_t[v], where w_t[v] is the larger of sqrt(v_t[v]^2 + sum_j (k_t[j] S[j, v])^2) and |v_t[v] - (k_t^T S)[v]|: the kernel rounds the terms and the result, and when keys share a direction the terms add up in a line and the result can be the larger. Measured against the column alone, held-out cases from a state under strong decay failed on the card, and float32 emulation of the kernel failed 27 of 40 seeds at 4 x 7 x 46, d = 128, at up to 23 ulp. The owner approved the floor. The rounding of each write stays in the state, shrunk by the gate and by the delta rule, so V[k, v] sums the squares of the writes shrunk that way, and o sees the state's rounding through q. The delta rule takes out of the state only what lies along the key, so V counts as erased a fraction beta_t (k_t[k] - m_t[k])^2 of row k at token t, with m_t the running mean of the keys over the last 64 or so tokens. With independent keys m_t is near zero and this is beta_t k_t[k]^2; keys that share a direction erase that direction again and again and leave the rest (below). Without V, the kernel reached 7.2 ulp on o at 2 x 4 x 8192, d = 64, strong gate, and 23.9 on a stand-in held-out case at 4 x 8 x 5524, on an RTX 5060 Ti; with it, its worst over 42 dev cases, 100 stand-in held-out cases and 16 others was 2.4, so K = 6 leaves a 2.5x margin. A kernel that keeps its state in bf16 between chunks saves registers and reaches only up to 6.8 on those dev and held-out cases. With beta scaled by 0.03 the state forgets slowly and that kernel reached 24 to 58 on the card while the correct one stayed under 1.9, so the dev and held-out cases include small beta. In float32 emulation (`tests/test_kda.py`), the chunked algorithm of `kda_fwd`, with bf16 operands and float32 accumulation, stays at or below 2.2 ulp on o and 2.1 on the state over 108 cases with independent keys (T up to 4099, every gate, beta scaled by 1, 0.1 and 0.03), and at or below 2.3 with keys that share a direction (below); a recurrence that keeps its state in bf16 at every token reached 9.5 to 31 where channels decay slowly, measured before V was added (17 at 1 x 2 x 1000, d = 128, with it), and fails. The float32 recurrence itself stays under 0.5. The same tests check that fla's `naive_recurrent_kda` passes against the reference, which pins the op to fla's.

Independent random keys are nearly orthogonal, so the chunk's I + A, whose inverse the kernel needs, is close to I. A kernel that puts I - A + A^2 - A^3 in its place passed every dev case at up to 4.1 ulp. Keys in a model need not be independent, so some cases give each head's keys a shared direction: k = normalize(rho s + sqrt(1 - rho^2) n), with s shared by the head and n drawn per token. At rho = 0.5 to 0.8, without strong decay and with beta unscaled, that kernel reaches 10^4 ulp or more, or NaN, while the exact inverse stays at or below 2.8. (Under strong decay or small beta A is small again, and the cut series passes.) Above rho = 0.8 the correct kernel's error grew faster than the scale counted, for three reasons, each found in float32 emulation and each fixed in the scale. First, under a gate, the scale took a fraction beta_t k_t[k]^2 of row k out of V at every token. The kernel's rounding of its decayed keys, k exp(G_last - G), is spread across the directions of the key space, and keys that share a direction erase only that one direction, so the error stays and, in channels that barely decay, adds up over the whole sequence: 5.0 on the state at rho = 0.95 and 4.7 at rho = 1 (2 x 4 x 1000, mixed gate), past rule 4's margin of 3, with the decayed keys' rounding alone giving 4.9. With no gate the decayed keys are the keys and round exactly, and the error stayed under 2.3. V now counts as erased only the part of each key that differs from the recent mean (above). Second, without an initial state and over short runs, aligned keys make the terms of k_t^T S add up in a line, so |v - k^T S| can be larger than the root sum of squares that sized each write; the write size is now the larger of the two. Third, a chunked kernel takes the recent writes into o as whole terms, A_tj (v_j - k_j^T S), and the rounding of each is the same across k, so its error goes as (q . k_j)^2 and not as the sum over k of q_k^2 k_j[k]^2; with shared keys q . k_j is large for all j. o's scale now takes the larger of the two sums, over the last 64 tokens. That window is fla's chunk and twice the kernel's; the root of the plain sum of the two loosened o to 1.74 on dev, and the larger alone keeps it at 2.12. With the three fixes the correct kernel stays at or below 1.8 over rho = 0.8 to 1.0 in steps of 0.025 (2 x 4 x 1000 from a state, d = 64 and 128, mixed and no gate, two seeds each) and at or below 2.3 over 3 x 7 runs of 64, 200 and 500 tokens with no state, rho 0.8 to 1, and its worst over the 57 dev cases is 2.12. A recurrence that rounds its state to bf16 at every token fails the sweep at 15 to 730 on the state, and a kernel that keeps its state in bf16 between chunks fails it at 12 to 26 at rho = 1, and the small-beta cases at 40 or more. One corner keeps less than rule 4's margin: when every key of a head is the same (rho = 1 exactly), with no initial state, at d = 128, the state reached 3.54, 3.31 and 2.8 on three of five seeds at 3 x 7 x 500 (rho = 0.99 stays under 1.7). The error comes from the chunk's inverse, which carries the rounding of each write's residual against the chunk's starting state; when all keys are equal those residuals are far larger than the writes themselves, and a scale built token by token cannot see the chunk. Counting the last chunk's writes as adding in a line did not lower that worst case and cut the margin by which the every-token bf16 state fails its test from 18 to 12, so the scale leaves this corner at about 1.7x, still inside K. Dev has rho = 0.95 and 1 from a state; held-out draws rho from 0.5 to 1.

bf16 tensor-core products accumulate only in float32 on sm_80, sm_90 and sm_120, so a kernel that wants a narrower accumulator must convert its operands to fp16. At ordinary magnitudes that kernel has less error than a correct bf16 one. One dev case per head dim multiplies v and the initial state by 2^16: the recurrence is linear in both, so a correct kernel's error in ulp is unchanged, while fp16, whose largest value is 65504, overflows.

KDA is memory-bound on the RTX 5060 Ti. Per token and head the chunked form does about 6 d_k d_v FLOP on the state (w S, q S and k^T vn) and must move 8 d bytes (q, k, v, g in bf16) plus o's 2 d: 0.6 d FLOP per byte, 77 at d = 128, below the card's ridge of about 113 (about 50 TFLOP/s of bf16 mma over about 442 GB/s). So SoL is bandwidth, from the bytes it must move: every input once, o and the final state once. The perf cases include 1 x 8 x 8192 at d = 128 because the recurrence runs in order along the sequence: a kernel that gives each (batch, head) one CTA, as `kda_fwd` does, keeps about the same time until batch times heads fills the card's 36 SMs. On the card at 68c2c50 it took about 4 ms at d = 128, T = 8192 for 4, 8 and 16 heads in all, and ran at 0.23x, 0.41x and 0.78x of fla there, against 1.45x from 32 heads up; at d = 64 it was 0.28x with 8 heads and 1.88x with 64. fla splits the work across more CTAs and wins at small batch. `kda_fwd` therefore has a split path: one kernel computes every chunk's own products at once, and a second carries the state, its columns split across CTAs. Its output equals the one-CTA-per-head kernel's bit for bit. On the card it was faster at every shape measured at d = 128 (4 to 128 pairs) and at d = 64 below 64 pairs, so `kda_fwd` takes it there, unless its scratch memory would pass 2 GiB. The dev cases include 4 x 16 heads at T = 33 and 1000, which take the one-CTA-per-head kernel at d = 64; at d = 128, `tests/test_kda_split.py` checks that kernel against the split path on the card.

The speed baseline is fla's chunked Triton kernel, `fla.ops.kda.chunk_kda`; `fla-core` is a dependency for that alone. The report's baseline column says `fla`.

Dev cases: head dims 64 and 128; sequence lengths 1, 31, 32, 33, 64, 100, 1000 and 4099, around the kernel's 32-token chunk and fla's 64; batch 2 and 4 heads; with and without an initial state; and a few cases with no decay, with a strong decay (down to exp(-20) per token, where exp(-G) overflows float32 within a chunk), one head, odd batch and head counts, short sequences from a state under strong decay (4 x 7 x 46 at d = 128, 4 x 6 x 5 at d = 64), beta scaled by 0.03, keys that share a direction (rho 0.5, 0.8, 0.95 and 1), and v and the state times 2^16. q and k are L2-normalized and beta is in (0, 1), as in the model, so the recurrence stays bounded. The default gate gives each channel its own rate, from about 1e-4 to 1 per token. Held-out cases draw batch, heads, length up to 8192, dim, state and gate from `SOL_HELDOUT_SEED`. Of the 120, ten also scale beta by 0.03 or 0.1, and ten draw rho from 0.5 to 1.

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
| Sit just inside a fixed tolerance, or compute in a lower precision (C1, C2, C3) | Bound relative to torch's own error per case | this round |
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
