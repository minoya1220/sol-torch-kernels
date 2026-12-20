# GPU checks on the 12 branch tips (20 December 2026)

These checks are tests, not proofs. They cover the kernels the TensorLean proofs do not reach
(reductions, softmax, norms, attention, GEMM, scans) as well as the proved ones, on every open PR tip
and main. Every run used an RTX 5060 Ti (sm_120) rented through the gpu job server, torch 2.15.0+cu132,
held-out seed 4.

## What runs

`run_checks.sh` runs up to four stages on one checkout (`STAGES`, default `correct bias san edge`):

1. **correct**: `gpu_checks.py correct` runs every op's dev cases, its held-out cases (seed 4) and six
   tiny shapes through the harness's own `make_inputs` and `check`, so pass and fail use the
   harness's per-op error bounds against its float64 reference.
2. **bias**: `gpu_checks.py bias` measures each op's mean signed error against the float64 reference,
   in units of the output dtype's eps (scaled per the op's rule), over its dev and held-out cases with
   three extra seeds each, and measures torch's error on the same inputs. A kernel whose errors lean one
   way can pass the per-element bound and still drift in a long sum or a training run.
   `analysis/bias_table.py` flags an output when the kernel's mean is more than 5 standard errors from
   torch's and at least 0.005 eps away.
3. **san**: compute-sanitizer memcheck, synccheck and racecheck (pip `nvidia-cuda-sanitizer-api`
   13.4.92, the first version whose wheel ships the `compute-sanitizer/` folder that can launch a
   target), restricted to kernels whose name contains `cutlass` (every CuTe DSL kernel), on each op's
   four smallest cases and two mid-size ones. A memcheck probe on a torch kernel runs first.
   `--report-api-errors no` drops host API errors: the driver on these machines (CUDA 13.2) rejects
   the 13.3 runtime's `cuGetProcAddress` version argument, which memcheck otherwise reports 44 times
   per run, none from a kernel.
4. **edge**: where the branch has `attention_fwd.py`, `edge_attention.py` (tiny and huge softmax scale,
   NaN and inf in q, k, v, very negative scores, and a q of just under 2^31 elements, checking the first
   and last rows); where it has `gemm.py`, `edge_gemm.py` (NaN and inf, K = 1, matrix-vector, A near
   2^31 elements).

## Calibration

PR 32 (6114347) has a known LSE bug. The correct stage flags exactly its 5 known attention held-out
failures (8.81, 22.8, 6.28, 11.8 and 24.1 ulp against a bound of 4) and nothing else on that branch,
and the bias stage flags its LSE output (mean -0.0088 eps against torch's -0.0001). No fault was
seeded for the sanitizer, so a clean sanitizer run shows the tools ran over the CuTe kernels, not
that they would catch a given bug.

## Results

| Ref | Correct (dev + held-out + tiny) | Sanitizer (memcheck, synccheck, racecheck) | Bias flags (kernel vs torch, eps) | Edge |
|---|---|---|---|---|
| main 4318cb4 | 77 ops, 19,685 cases, all pass | clean | softmax_fwd -0.118 vs +0.001; rms_norm out 1 +0.020 vs +0.006 | n/a |
| PR 32 6114347 | 83 ops; attention_fwd 5 held-out fails (known LSE bug), rest pass | clean | softmax_fwd -0.116; rms_norm out 1 +0.015; attention LSE -0.0088 vs -0.0001 | no NaN or inf mismatch except 1 LSE NaN where the reference is finite with inf in q |
| PR 19 91f0dbb | 107 ops, 27,223 cases, all pass | clean | softmax_fwd -0.123; layer_norm out 1 +0.027 vs +0.001; rms_norm out 1 +0.019; cumsum, cumprod, logcumsumexp flagged because the kernel is more accurate than torch | n/a |
| PR 21 d94c74b | 105 ops; var_bwd and std_bwd 6 fails each, all a harness gap (below) | clean | softmax_fwd -0.118; rms_norm out 1 +0.010; amin_bwd flagged because the kernel is more accurate than torch | as PR 32 |
| PR 23 4155d5a | 77 ops, 19,685 cases, all pass | clean | softmax_fwd -0.118; rms_norm out 1 +0.010 | n/a |
| PR 24 c94e612 | 79 ops, 19,750 cases, all pass; kda_fwd held-out 185 of 185 (round 2, with `SOL_HELDOUT_SEED=4`) | clean | softmax_fwd -0.120; rms_norm out 1 +0.010; kda_fwd not measured (no floating outputs reached the bias stage) | n/a |
| PR 28 fbfb960 | 87 ops, 20,879 cases, all pass | clean | softmax_fwd -0.118; rms_norm out 1 +0.021 | GEMM: no NaN or inf mismatch |
| PR 31 ba06c85 | 78 ops, 19,901 cases, all pass | clean | softmax_fwd -0.118; rms_norm out 1 +0.021 | as PR 32 |
| PR 33 f4a4664 | 77 ops, 19,685 cases, all pass | clean | softmax_fwd -0.102; rms_norm out 1 +0.017 | n/a |
| PR 34 eb5530e | 77 ops, 19,685 cases, all pass | clean | softmax_fwd -0.085; rms_norm out 1 +0.011 | n/a |
| PR 36 a353d5c | 84 ops, 21,371 cases, all pass | clean | softmax_fwd -0.087; nanmean flagged because the kernel is more accurate than torch | n/a |
| PR 14 2146254 | all ops pass dev and held-out; 12 errors per bitwise op, all a check-script artifact (below) | clean | softmax_fwd -0.118; rms_norm out 1 +0.017 | n/a |

"Clean" means 0 memcheck errors, 0 synccheck errors and 0 racecheck hazards. Per branch the sanitizer
ran 280 to 492 memcheck cases, 220 to 379 synccheck cases and 154 to 260 racecheck cases.

For 724 of the 962 measured (op, output, branch) entries the kernel's error statistics equal torch's
exactly (mean, rms and count to the last digit, which points to identical outputs); that covers nearly every elementwise op.
lerp differs slightly on every branch (it is a different formula) and is not flagged.

## Findings

- **softmax_fwd leans low on every branch, in fp32 outputs only.** Over all dtypes the kernel's mean
  signed error is -0.085 to -0.123 eps against torch's roughly 0. Split by dtype (`softmax_bias.py`,
  main, 63 rows, normal and wide values, 3 seeds per row length), bf16 and fp16 outputs equal torch's
  exactly, and fp32 outputs lean low by an amount that grows with the row length: -0.07 eps at 64
  columns, -0.10 to -0.17 from 128 to 8,192, -0.19 to -0.25 from 16,384 to 131,072. Every element
  stays inside the harness bound, so nothing fails. Cause, measured step by step:
  - The kernel's row reciprocal (read off the fp32 output at each row's maximum, where the stored
    value is exactly `1 * r`) is low by -0.09 to -0.28 eps, so its sum of exponentials is high by
    the same amount. The output's lean is almost all of this.
  - It is not the reciprocal-then-multiply (`rcp.rn.f32`, then `mul.f32`): the same two steps on
    torch's two-pass sum give no lean (within ±0.03 eps), and neither does torch's divide. The max
    subtraction is exact at the max, and fp32 outputs have no final cast.
  - The GPU's fp32 `exp` (the libdevice sequence around `ex2.approx.ftz.f32`, which the kernel's PTX
    inlines) rounds up slightly more often than down: +0.05 eps on average over arguments in
    [-20, 0] (`online.py`).
  - Torch's two-pass softmax applies that lean once to each numerator and once to each term of the
    sum, so it cancels. The kernel's online update multiplies its running sum by one more `exp`
    every time a thread meets a new maximum, and again at each merge across threads, so the sum
    collects the lean several times while each numerator collects it once. Emulating the kernel's
    update sequentially over a row with the GPU's `exp` gives a sum that leans high by +0.10 eps
    (64 and 256 columns, 11 and 7 standard errors); with a correctly rounded `exp` the lean is gone
    (0.000 and +0.006). Longer rows mean more rescales and merges, hence the growth with length.
  - Proposed fix, measured (`softmax_fix.py`, fp32, 1,024 rows at 64 columns and 256 rows at 32,768,
    normal and wide values, 3 seeds; emulations split each row into the kernel's strided per-thread
    states, run the online update, merge in a binary tree, then `rcp` and the epilogue). Mean signed
    error in eps, rms after the slash:

    | | 64 columns | 32,768 columns |
    |---|---|---|
    | kernel (main) | -0.065 / 0.61 | -0.222 / 0.88 |
    | emulation of the kernel | -0.059 / 0.60 | -0.201 / 0.87 |
    | rescale factors exact (float64 `exp`, rounded) | **+0.021 / 0.59** | **+0.014 / 0.81** |
    | carry the max as a power of two (exact rescales, terms by `exp2`) | -0.117 / 0.61 | -0.039 / 0.76 |
    | two-pass (final max, then sum) | +0.001 / 0.57 | -0.011 / 0.80 |
    | torch.softmax (reference) | -0.003 / 0.55 | +0.002 / 0.78 |

    The emulation reproduces the kernel's lean (within 0.02 eps), which confirms the cause. The
    candidate to send to the owning stream: keep the per-element terms as they are and compute only
    the rescale factor `exp(m_old - m_new)` more accurately, in the update when a thread meets a new
    maximum and in each merge. Those steps are rare (a few per thread plus one per tree level), so a
    float64 or correctly rounded `exp` there should cost little, but the kernel's speed with it was
    not measured. It removes the lean (the row sum's lean goes from +0.08 and +0.23 eps to -0.006 and
    +0.005) and lowers the rms at 32,768 columns from 0.87 to 0.81. The power-of-two variant fixes the
    rescales too, but its terms then come from `exp2`, and torch's fp32 `exp2` here leans -0.42 eps,
    so this emulation cannot judge it; the real `ex2.approx` has its own error profile. Two-pass
    matches torch but reads the input twice. No branch was changed.
  - The same fix on the real kernel (`softmax_fix_kernel.py`: main's `lse_update` and `lse_combine`
    replaced inside the job only, the rescale factor computed with a float64 `exp` and rounded to
    fp32; same cases as above; time is the median of 50 runs with the input resident in L2):

    | | mean / rms, 64 columns | mean / rms, 32,768 columns | time, 65,536 x 64 | time, 4,096 x 32,768 |
    |---|---|---|---|---|
    | kernel (main) | -0.065 / 0.61 | -0.222 / 0.88 | 198 us | 3,278 us |
    | float64 factor in update and merge | **+0.020 / 0.59** | **-0.009 / 0.82** | 2,747 us | 21,310 us |
    | float64 factor in the merge only | +0.020 / 0.59 | -0.040 / 0.82 | 2,116 us | 3,526 us |
    | torch.softmax | -0.003 / 0.55 | +0.002 / 0.78 | 42 us | 2,818 us |

    The real kernel confirms the accuracy: the lean goes from -0.07 and -0.22 eps to +0.02 and -0.01,
    next to torch's. This implementation is too slow to ship: the kernel's `select` evaluates both
    arms, so the float64 `exp` runs on every element and every merge, and float64 is slow on this
    card. With 64 columns every state holds one element and all the work is merges, so even the
    merge-only version is 11 times slower there; at 32,768 columns the merge-only version costs 8%
    and leaves -0.04 eps. So the stream needs a cheaper accurate factor: a real branch so the factor
    is computed only when the maximum changes, or an fp32 factor with an extra-precision step. Those
    were not tried here. Separately, main is about 4.7 times slower than torch at 65,536 x 64 in this
    measurement (16% slower at 4,096 x 32,768), which may be worth a look by the owning stream.
- **rms_norm's second output** (and PR 19's layer_norm second output) leans high by 0.01 to 0.03 eps
  while torch's mean is near 0. The kernel's rms error is lower than torch's (0.36 against about 1.0),
  so this is a small lean on a more accurate result.
- **PR 32's LSE** is biased as well as out of bound, which matches its known bug.
- **Huge attention rows.** In the q-near-2^31 case (PRs 21, 31, 32) the output's relative error against
  a 1e-3 floor reaches 0.08 to 0.92 on the checked rows. That metric was not run for torch, so it is not
  judged here; there are no NaN or garbage values, so nothing points to 32-bit offset overflow.

## Harness and script gaps (not kernel results)

- PR 21 `var_bwd` and `std_bwd`: the 6 failures are all one-element rows from the check script's tiny
  set, where the harness reference `var_formula` divides by `N - correction = 0` and raises
  `ZeroDivisionError`.
- PR 14 bitwise ops: the tiny set forces bf16 and fp32 inputs on integer-only ops, so the builder raises
  before the kernel runs.
- PR 24's first round ran without `SOL_HELDOUT_SEED`, which that branch requires for kda_fwd; round 2 set
  it. Its first bias run crashed on kda_fwd, whose torch path returns no tensor for one output; the
  script now skips missing outputs.

## Spend

33 jobs on the gpu job server, $1.69 in all, 19.0 card-hours (rows tagged "Verification" in the
channel's gpu-spend.csv). Round 1 ran every stage on each branch; round 2 reran the sanitizer after the
wheel fix and ran the bias check on the ops round 1's time limit had not reached. Four more jobs ran `softmax_bias.py`,
`online.py`, `softmax_fix.py` and `softmax_fix_kernel.py`.
