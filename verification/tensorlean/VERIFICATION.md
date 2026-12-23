# Formal verification of elementwise kernels with TensorLean

501 elementwise kernels from main 4318cb4 (sm_120a PTX) are proved,
for every launch shape that meets the preconditions below, to write each output element from exactly
its own input elements, in every row and window including the partial last one, with nothing else in
memory touched: 17 ops compiled for bf16 and for fp16 (vector width 8), 25 ops compiled for fp32
(vector width 4), which adds maximum, minimum, relu, leaky_relu and the three-input ops clamp,
addcmul, addcdiv and lerp, all with inputs contiguous along the row, and 6 fp32 two-input ops (add,
sub, mul, div, maximum, minimum) compiled twice more: with the second input broadcast along the row
(row stride 0, as in adding a per-row bias) and with the first input broadcast. add, sub, mul and div
are also proved with either input broadcast in bf16 and in fp16 (16 kernels). add, sub, mul, div,
maximum and minimum are also proved in the vector-width-1 build that the builder launches when a row
has one element, in fp32, bf16 and fp16 (18 kernels), and 15 one-input ops are proved in their vector-width-1 build in all three dtypes (45
kernels), as are the three-input ops
clamp, addcmul, addcdiv and lerp in fp32 and clamp and addcmul in bf16 and fp16 (8 kernels). The 15 fp32 one-input ops are also proved in the build for an input
with any row stride (a strided view such as a transpose; 15 kernels), and 13 of them in bf16 and fp16
(26 kernels; relu and leaky_relu below). The 6 fp32 two-input ops are also proved
in the build where both inputs have any row stride (6 kernels), as are add, sub, mul and div in bf16 and
fp16 (8 kernels), and fp32 clamp, addcmul, addcdiv and lerp with all three inputs strided (4 kernels; lerp with the TensorLean fork's build, item 35). The 6 fp32 two-input ops are also proved in the two builds where one input is contiguous along the row and the other has any row stride (12 kernels), and add, sub, mul and div in bf16 and fp16 in the same two builds (16 kernels). The 6 fp32 two-input ops are also proved in the build with two outer dimensions (inputs contiguous along the row with any strides across the two outer dimensions, output dense across them; 6 kernels), and so are the 15 fp32 one-input ops (15 kernels). With the TensorLean fork ("TensorLean fork", items 25 to 38), the comparisons eq, ne, lt, le, gt and ge are proved in fp32, bf16 and fp16 with contiguous inputs (18 kernels), in fp32, bf16 and fp16 with either input broadcast along the row (36 kernels), and in fp32, bf16 and fp16 with both inputs strided or one contiguous and one strided, in either order (54 kernels), and in bf16 and fp16 maximum and minimum are proved in the contiguous, both broadcast, both-strided and both mixed builds and relu and leaky_relu in the contiguous and strided builds (32 kernels), and clamp and addcmul are proved in bf16 and fp16 at vector width 8 with contiguous inputs and with all three inputs strided (8 kernels) and in the six builds where some inputs are contiguous and the others strided (24 kernels), and addcdiv and lerp are proved in bf16 and fp16 in all of those builds and at vector width 1 (36 kernels; item 37 adds the mixed-precision add and sub they need), and clamp, addcmul, addcdiv and lerp are proved in fp32 in the six builds where some inputs are contiguous along the row and the others strided (24 kernels), and where (a bool condition choosing between two inputs) is proved in fp32, bf16 and fp16 with contiguous inputs (3 kernels; item 38). The claims are about TensorLean's exact-arithmetic model and about runs that finish: they show the kernel stores the same instruction term as the reference, not the same bits, and they say nothing about NaN inputs, `inf - inf`, `0 * inf`, division by an exact zero, whether a run finishes, or bf16 and fp16 leaky_relu pairs whose elements fall on opposite sides of 0 ("What the claims mean, and what they leave out"). How far the stored value is checked against the PyTorch op differs. For bf16 and
fp16:

| Ops | Value |
|---|---|
| neg, floor, ceil, trunc | equals the reference op exactly (a bf16 instruction that is the op) |
| abs, round, reciprocal, sqrt, div | per element, torch's own fp32 steps (widen, correctly rounded fp32 op, round to bf16); in full windows two results are rounded by one `cvt.rn.bf16x2.f32`, whose agreement with two separate roundings is that instruction's semantics, not proved |
| add, sub, mul, square | one correctly rounded bf16 or fp16 operation; torch rounds through fp32, which agrees by a standard double-rounding result (Figueroa, 1995: fp32's 24 bits are at least 2p + 2 for bf16's p = 8 and fp16's p = 11) not proved here |
| rsqrt, exp2, hardsigmoid, hardswish | indexing and memory only: value not checked against the reference (`.approx` instructions, or a different formula) |
| add, sub, mul, div, vector width 1 | equals the op's reference (`W1Specs`, `rfl`): one bf16 or fp16 operation for add, sub, mul, torch's fp32 steps for div |
| maximum, minimum, vector width 1 | indexing and memory proved; value as the select read off the kernel |
| maximum, minimum (contiguous, either input broadcast, both inputs strided, one input contiguous and one strided), relu, leaky_relu (contiguous, strided), vector width 8 (TensorLean fork) | indexing and memory proved; value as the select read off the kernel, two 16-bit results packed per 32-bit store; for leaky_relu, a full window's claim is empty for a pair whose elements fall on opposite sides of 0 ("What the claims mean") |
| where, vector width 8, contiguous (TensorLean fork) | indexing and memory proved; value as the select read off the kernel: each element is the first input's where its condition byte is not 0, else the second input's, two 16-bit results packed per 32-bit store |
| neg, floor, ceil, trunc, square, vector width 1 | as the contiguous op above (`W1USpecs`, `rfl`) |
| abs, round, reciprocal, sqrt, vector width 1 | torch's own fp32 steps for every element (`W1USpecs`, `rfl`): each element is rounded by itself, so the paired rounding instruction of the width-8 build does not appear |
| rsqrt, exp2, hardsigmoid, hardswish, vector width 1 | indexing and memory only; `W1USpecs` checks the stored term is the width-8 kernel's single-element term |
| relu, leaky_relu, vector width 1 | indexing and memory proved; value as the select read off the kernel |
| clamp, addcmul, vector width 1 | indexing and memory proved; value as the kernel's formula read off it (clamp: the compare-and-select; addcmul: one fp32 fused multiply-add of the two 16-bit factors and the widened input, rounded once to bf16 or fp16) |
| clamp, addcmul, vector width 8, contiguous or all three inputs strided (TensorLean fork) | indexing and memory proved; value as the kernel's formula read off it, as at vector width 1, two 16-bit results per 32-bit store (clamp: two selects packed; addcmul: the two fp32 results rounded together by one `cvt.rn.bf16x2.f32` or `.f16x2`) |
| add, sub, mul, div with either input broadcast | as the contiguous op above (div: in tail windows only; in full windows its paired rounding instruction is not checked). For add and mul the compiler puts the two operands in a different order in some halves; `F32Comm` proves exact add and mul commute in TensorLean's value semantics, so `B16BSpecs` and `B16ASpecs` show every half has the reference's value |
| add, sub, mul, both inputs strided | one correctly rounded bf16 or fp16 operation, for each element and for each packed pair (`SsBSpecs`, `rfl`), with the same double-rounding note as the contiguous add, sub and mul |
| div, both inputs strided | per element, torch's own fp32 steps (`SsBSpecs`, `rfl`); in full windows the two fp32 quotients of each 32-bit store are rounded by one `cvt.rn.bf16x2.f32` (or `.f16x2`), whose agreement with two separate roundings is not proved |
| add, sub, mul, first input contiguous, second strided | one correctly rounded bf16 or fp16 operation, for each element (`MxBSpecs`, `rfl`) and for each packed pair: `rfl` for sub, and for add and mul (operands in the other order) `MxBSpecs.add_vt_val` and `mul_vt_val` with `F32Comm`; the same double-rounding note as the contiguous add, sub and mul |
| div, first input contiguous, second strided | as div with both inputs strided (`MxBSpecs`, `rfl`), with the same paired-rounding gap |
| add, sub, mul, first input strided, second contiguous | one correctly rounded bf16 or fp16 operation on (first input, second input), for each element and for each packed pair (`NxBSpecs`, `rfl`), with the same double-rounding note |
| div, first input strided, second contiguous | as div with both inputs strided (`NxBSpecs`, `rfl`), with the same paired-rounding gap |
| neg, floor, ceil, trunc, square, strided input | equals the reference op exactly, for each element and for each packed pair (`UsBSpecs`, `rfl`) |
| abs, round, reciprocal, sqrt, strided input | per element, torch's own fp32 steps (`UsBSpecs`, `rfl`); in full windows each pair of results is the same fp32 computation on each element, rounded by one `cvt.rn.bf16x2.f32` (or `.f16x2`), whose agreement with two separate roundings is not proved |
| rsqrt, exp2, hardsigmoid, hardswish, strided input | indexing and memory only; `UsBSpecs` checks the single-element term is the contiguous kernel's and the pair term is that computation on each element |

For fp32:

| Ops | Value |
|---|---|
| add, sub, mul, div, neg, abs, square, floor, ceil, trunc, round, reciprocal, sqrt | equals the reference op exactly: torch computes each as one correctly rounded fp32 operation (or the exact sign or rounding-to-integer operation), and the kernel stores exactly that instruction's result |
| addcdiv | torch's fp32 steps with the default `value = 1`: the correctly rounded quotient, then the correctly rounded sum |
| maximum, minimum, relu, leaky_relu, clamp | indexing and memory proved; the stored value is the compare-and-select shown in each instance's `ut` (for maximum: `isnan(b) ? b : (a <= b ? b : a)`), not checked against a separate reference |
| addcmul, lerp | indexing and memory proved; the stored value is the kernel's formula (addcmul: one fused multiply-add `fma(t1, t2, input)`; lerp: torch's two-branch formula on `abs(weight) < 0.5`), not checked against a separate reference |
| add, sub, mul, div, second input broadcast | the torch fp32 op on (first input, broadcast element); for add and mul the compiler puts the operands in the other order in vector lanes 1 to 3 (`b + a`); `F32Comm` proves that exact add and mul commute in TensorLean's value semantics, so `F32BSpecs.add_vf_val` and `mul_vf_val` show every lane has the reference's value |
| maximum, minimum, second input broadcast | indexing and memory proved; value as the select read off the kernel |
| add, sub, mul, div, first input broadcast | the torch fp32 op on (broadcast element, second input's element), every lane, checked by `rfl` in `F32ASpecs` |
| maximum, minimum, first input broadcast | indexing and memory proved; value as the select read off the kernel |
| rsqrt, exp2, hardsigmoid, hardswish | indexing and memory only: value not checked against the reference |
| add, sub, mul, div, vector width 1 | equals the reference op exactly (`W1Specs`, `rfl`) |
| maximum, minimum, vector width 1 | indexing and memory proved; value as the select read off the kernel |
| neg, abs, square, floor, ceil, trunc, round, reciprocal, sqrt, vector width 1 | equals the reference op exactly (`W1Specs`, `rfl`) |
| rsqrt, exp2, hardsigmoid, hardswish, relu, leaky_relu, vector width 1 | indexing and memory only: value not checked against the reference; `W1Specs` checks it is the same term the width-4 kernel stores |
| addcdiv, vector width 1 | torch's fp32 steps, as above (`W1TSpecs`, `rfl`) |
| clamp, addcmul, lerp, vector width 1 | indexing and memory proved; `W1TSpecs` checks the stored term is the width-4 kernel's |
| neg, abs, square, floor, ceil, trunc, round, reciprocal, sqrt, strided input | equals the reference op exactly (`UsSpecs`, `rfl`) |
| add, sub, mul, div, both inputs strided | equals the reference op exactly (`SsSpecs`, `rfl`) |
| maximum, minimum, both inputs strided | indexing and memory proved; `SsSpecs` checks the stored term is the contiguous kernel's select |
| addcdiv, all three inputs strided | torch's fp32 steps, as above (`S3Specs`, `rfl`) |
| add, sub, mul, div, first input contiguous, second strided | the torch fp32 op (`MxSpecs`, `rfl`); in full windows add and mul have the operands in the other order, and `MxSpecs.add_vt_val` and `mul_vt_val` show the reference's value with `F32Comm` |
| maximum, minimum, first input contiguous, second strided | indexing and memory proved; `MxSpecs` checks the stored term is the both-strided kernel's select |
| add, sub, mul, div, first input strided, second contiguous | the torch fp32 op on (first input, second input) in both windows (`NxSpecs`, `rfl`) |
| maximum, minimum, first input strided, second contiguous | indexing and memory proved; `NxSpecs` checks the stored term is the both-strided kernel's select |
| clamp, addcmul, all three inputs strided | indexing and memory proved; `S3Specs` checks the stored term is the contiguous kernel's |
| addcdiv, some inputs contiguous and others strided (six builds) | torch's fp32 steps, as above (`F32XSpecs`, `rfl`); in full windows of the build with the first input contiguous and the others strided the add has its operands in the other order, and `F32XSpecs.addcdiv_css_full` shows the reference's value with `F32Comm` |
| lerp, all three inputs strided | indexing and memory proved; `S3LSpecs` checks the tail stores the contiguous kernel's term and the full windows a term with an fma's product in the other order, which has the same value (`ffma_comm`) |
| bf16 and fp16 addcdiv, lerp, all builds | indexing and memory only; `T16XSpecsB` checks that each mixed-stride kernel stores the all-strided kernel's term, as for clamp and addcmul, except the full windows of six lerp kernels, which pack and compute their two results differently and are not checked |
| bf16 and fp16 clamp, addcmul, some inputs contiguous and others strided (six builds) | indexing and memory proved; `T16XSpecs` checks the stored term is the all-strided kernel's (item 33), with each contiguous input's operands taken as the halves of its 32-bit cell, or, in full windows of four addcmul kernels, that term with the mixed-precision fma's factors swapped, which has the same value (`ffmaMix_comm`) |
| clamp, addcmul, lerp, some inputs contiguous and others strided (six builds) | indexing and memory proved; `F32XSpecs` checks the stored term is the contiguous kernel's, or, in full windows of six of the eighteen kernels, a term with the operands of a multiply or of an fma's product swapped, which has the same value (`ffma_comm`, `F32Comm.fbin_mul_comm`) |
| rsqrt, exp2, hardsigmoid, hardswish, relu, leaky_relu, strided input | indexing and memory only; `UsSpecs` checks the stored term is the contiguous kernel's |
| where, contiguous (TensorLean fork) | indexing and memory proved; value as the select read off the kernel: each element is the first input's where its condition byte is not 0, else the second input's |

The reference computations are written by hand in `sol/Sol/UnSpecs.lean`, `sol/Sol/EwSpecs.lean`,
`sol/Sol/SpecsF16.lean` and `sol/Sol/F32Specs.lean`
from each op's definition, separately from what the generators read off the kernels, and Lean checks
that each kernel stores exactly them.

Lean's kernel checks the proofs, and they use only Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`): no `sorry`, no new axioms, no `native_decide`. The other kernels
are not verified; the table under "Coverage" says why for each elementwise op.

## Summary (Sunday 20 December 2026)

Every row below is a family of compiled kernels from main 4318cb4 (sm_120a PTX). "Value checked" means
Lean checks (`rfl`) that the stored value is a hand-written reference computation of the PyTorch op,
with the gaps stated in the tables above: torch's double rounding for 16-bit add, sub, mul and square,
and the paired rounding instruction (`cvt.rn.bf16x2.f32`) in full windows of 16-bit ops computed in
fp32. "Indexing and memory only" means each output element is proved to come from exactly its own input
elements through the kernel's own formula, with nothing else in memory touched, but that formula is not
checked against a separate reference.

| Kernel family | Proved | Value checked | Indexing and memory only |
|---|---|---|---|
| bf16 and fp16, vector width 8, contiguous (17 ops each) | 34 | 26 | 8: rsqrt, exp2, hardsigmoid, hardswish |
| fp32, vector width 4, contiguous (25 ops) | 25 | 14 | 11: maximum, minimum, relu, leaky_relu, clamp, addcmul, lerp, rsqrt, exp2, hardsigmoid, hardswish |
| fp32 two-input, one input broadcast along the row (either input) | 12 | 8 | 4: maximum, minimum |
| bf16 and fp16 add, sub, mul, div, one input broadcast (either input) | 16 | 16 (div: tail windows only) | 0 |
| vector width 1, two inputs, all dtypes | 18 | 12 | 6: maximum, minimum |
| vector width 1, one input, all dtypes | 45 | 27 | 18: rsqrt, exp2, hardsigmoid, hardswish, relu, leaky_relu |
| vector width 1, three inputs (fp32 4 ops; bf16, fp16 clamp, addcmul) | 8 | 1: fp32 addcdiv | 7 |
| fp32 one input, any row stride | 15 | 9 | 6 |
| bf16 and fp16 one input, any row stride | 26 | 18 | 8 |
| fp32 two inputs, both strided | 6 | 4 | 2: maximum, minimum |
| bf16 and fp16 add, sub, mul, div, both inputs strided | 8 | 8 | 0 |
| bf16 and fp16 add, sub, mul, div, one input contiguous and one strided (either order) | 16 | 16 | 0 |
| fp32 clamp, addcmul, addcdiv, all three inputs strided | 3 | 1: addcdiv | 2 |
| fp32 two inputs, one contiguous and one strided (either order) | 12 | 8 | 4: maximum, minimum |
| fp32 two inputs, two outer dimensions, output dense across them | 6 | 4 | 2: maximum, minimum |
| fp32 one input, two outer dimensions, output dense across them | 15 | 9 | 6 |
| fp32 comparisons (eq, ne, lt, le, gt, ge), contiguous, bool output (TensorLean fork) | 6 | 6 | 0 |
| bf16 and fp16 comparisons (eq, ne, lt, le, gt, ge), contiguous, bool output (TensorLean fork) | 12 | 12 | 0 |
| fp32 comparisons, one input broadcast along the row (either input), bool output (TensorLean fork) | 12 | 12 | 0 |
| bf16 and fp16 comparisons, one input broadcast along the row (either input), bool output (TensorLean fork) | 24 | 24 | 0 |
| fp32 comparisons, both inputs strided or one contiguous and one strided (either order), bool output (TensorLean fork) | 18 | 18 | 0 |
| bf16 and fp16 comparisons, both inputs strided or one contiguous and one strided (either order), bool output (TensorLean fork) | 36 | 36 | 0 |
| bf16 and fp16 maximum, minimum (six builds), relu, leaky_relu (contiguous, strided), vector width 8 (TensorLean fork) | 32 | 0 | 32: all |
| bf16 and fp16 clamp, addcmul, vector width 8, contiguous (TensorLean fork) | 4 | 0 | 4: all |
| bf16 and fp16 clamp, addcmul, all three inputs strided (TensorLean fork) | 4 | 0 | 4: all |
| fp32 clamp, addcmul, addcdiv, lerp, some inputs contiguous and others strided, six builds (TensorLean fork) | 24 | 6: addcdiv | 18: clamp, addcmul, lerp |
| fp32 lerp, all three inputs strided (TensorLean fork) | 1 | 0 | 1: lerp |
| bf16 and fp16 clamp, addcmul, vector width 8, some inputs contiguous and others strided, six builds (TensorLean fork) | 24 | 0 | 24: all |
| bf16 and fp16 addcdiv, lerp: vector width 8 contiguous, all three inputs strided, the six mixed builds, and vector width 1 (TensorLean fork) | 36 | 0 | 36: all |
| where (bool condition), fp32, bf16 and fp16, contiguous (TensorLean fork) | 3 | 0 | 3: all |
| **Total** | **501** | **295** | **206** |

Out of reach, with the instruction or construct that stops each:

| Kernels | Reason |
|---|---|
| exp, log, log2, log10, expm1, tanh, sigmoid, silu, elu, softplus | the executor stops; for exp, log2 and tanh at integer bit operations on float values (`shl`, `shr`, integer `add` on float bits) |
| gelu, gelu_tanh, mish, erf, erfc | the parser rejects `copysign.f32` |
| fmod, remainder | not run: their PTX uses `copysign.f32`, which stops the parser on the ops above |
| log1p | the parser rejects the `.f32` modifier on a bf16 instruction |
| sin, cos, tan | a call with `.param` arguments, which the parser rejects |
| pow, atan2 | not run: their PTX uses integer bit operations on float values, which stop the executor on exp, log2 and tanh |
| mixed dtypes | the release's parser rejects `add.rn.f32.bf16` and `sub.rn.f32.bf16`; not tried with the fork's rewrite of them (item 37) |
| more than one outer dimension, except the fp32 one-input and two-input ops with two outer dimensions and an output dense across them | the kernel divides by two raw launch parameters (`div.s32` by the window count and by the first outer size); a two-parameter nonzero-divisor rewrite (`Sol/NzDiv2.lean`) covers both, but templates were built only for fp32 one-input and two-input ops, and their proofs place output row `q` at `o + 4 q so`, which needs `so1 = S0 so`; other families, three or more outer dimensions and outputs with independent outer strides have no template |
| misaligned pointers or strides | the kernel's fallback path packs loaded 16-bit halves; the executor rejects it, and `Sol/PackGap.lean` proves that a rule accepting it would be false under TensorLean's current value agreement, so the fix is in TensorLean's core ("Reduction attempt", item 3) |
| reductions, GEMM, attention | loops, warp shuffles, shared memory with barriers, `mma.sync`, `ldmatrix`, `cp.async`; TensorLean's grid value theorem excludes collectives, and its executor stops at loops (`Sol/LoopRule.lean` adds a loop rule). The fp32 row sum is proved for one fixed launch with the TensorLean fork, for the kernel with a 32-lane team per row and for the one with a 128-lane team that combines its four warps through shared memory and a barrier, and the fp32 L2 norm, L1 norm, row mean, row maximum, row minimum, infinity norm, variance, standard deviation, variance or standard deviation with mean, `any` and `all`, the row maximum and minimum with their index, `argmax` and `argmin`, with a 128-lane team ("TensorLean fork", items 3, 5 to 15, 18, 19, 23 and 24); "Reduction attempt" lists what stopped it with the release |

GPU checks cover what the proofs do not. On main and the 11 open PR tips, every op ran its dev,
held-out (seed 4) and tiny cases through the harness's own checks; each op's smallest cases also ran
under compute-sanitizer memcheck, synccheck and racecheck; each op's mean signed error was compared
with torch's; and attention and GEMM ran edge cases. Every kernel result passes except PR 32's 5 known LSE held-out failures (the
other non-pass lines are harness and check-script gaps, listed there); the sanitizer is clean on every
branch; softmax_fwd's output leans low by about 0.1 eps on every branch, inside the
per-element bound. Scripts and per-branch results: `verification/gpu-checks/RESULTS.md`.

The softmax lean is in fp32 outputs only (bf16 and fp16 outputs equal torch's) and grows with the row
length, from -0.07 eps at 64 columns to about -0.2 at 32,768 and -0.25 at 131,072. Its cause is the online update, not the
reciprocal or the cast: the GPU's fp32 `exp` rounds up slightly more often than down (+0.05 eps on
average), torch's two-pass softmax applies that once to the numerator and once to each term of the
sum so it cancels, but the kernel multiplies its running sum by another `exp` at every new row
maximum and at every merge across threads, so the sum comes out high (+0.09 to +0.28 eps) and every
output low. An emulation of the kernel's update with a correctly rounded `exp` has no lean. The
proposed fix for the owning stream keeps the per-element terms and computes only the rescale factor
`exp(m_old - m_new)` accurately (float64 or correctly rounded), at new maxima and at merges. Emulated
on a card against torch, it takes the mean error from -0.06 to +0.02 eps at 64 columns and from -0.20
to +0.01 at 32,768 (torch: -0.003 and +0.002); the emulation of the current update matches the real
kernel within 0.02 eps. Applied to the real kernel inside a GPU job (no branch changed), it gives
+0.02 and -0.01 eps, but a float64 `exp` in the kernel's `select` runs on every element and makes it
6.5 to 14 times slower, so the stream needs a cheaper accurate factor (a real branch, or an fp32
extra-precision step). Numbers and scripts (`softmax_bias.py`, `online.py`, `softmax_fix.py`,
`softmax_fix_kernel.py`): `verification/gpu-checks/RESULTS.md`.

## What the claims mean, and what they leave out

An audit of the definitions behind these proofs (23 December, `audit-definitions/FINDINGS.md` in the
project files) found the points below; they hold for every theorem here.

- **Same instruction term, not same bits.** TensorLean's semantics computes every float instruction
  exactly: no rounding, no `.ftz` flush, no range limit, one zero. Each theorem says the output cell
  holds the exact value of the kernel's instruction term, and the value checks (`F32Specs` and the
  others, `rfl`) show that this term is, symbol for symbol and modifiers included, the hand-written
  reference's term. Wherever the tables say "equals the reference op exactly", they mean this. That the
  kernel and torch give the same bits follows only from an argument made outside Lean: the hardware
  rounds each instruction as its opcode and modifiers say, so identical instruction terms give identical
  bits, and torch's op is that instruction sequence. The audit checked that nothing in the proofs breaks
  that argument: the executor folds only integer and predicate operations, `selp` with equal arms and
  lane reads of packed operations, and the value lemmas beyond `rfl` (`fp_add_comm`, `fp_mul_comm`,
  `ffma_comm`, `ffmaMix_comm`) are commutations IEEE arithmetic also has.
- **Nothing about NaN, inf - inf, 0 * inf or division by zero.** The value claim covers only inputs for
  which the reference has a value. The semantics has none for a NaN operand of arithmetic, `inf - inf`,
  `0 * inf`, division or `rcp` by an exact zero (IEEE gives an infinity whose sign is the zero's, which
  the model cannot carry) and `sqrt` of a negative, so for those inputs the claim is empty. The
  theorems say nothing about NaN propagation or the sign of zero. Selects decide NaN from the input
  bits, so maximum, minimum, the comparisons and the other selects do cover NaN inputs.
- **Only runs that finish.** Every theorem assumes a finished run (`hrun`, `hfin`). None shows that a
  run finishes, and no module exhibits a concrete launch whose run finishes, so no theorem is shown to
  say something non-empty.
- **bf16 and fp16 leaky_relu, full windows.** The claim is empty for every 32-bit pair whose two
  elements fall on opposite sides of 0: the kernel packs an input element (an integer bit pattern)
  beside a computed product, and the fork's pack term (`Fn2.packD`) has no value for such a pair (item
  1). Pairs on the same side of 0 and the tail window are covered. This holds for the contiguous and
  strided builds (`UnLeakyRelu`, `UsLeakyRelu` and their `F16` versions); maximum, minimum, relu,
  clamp and `where` select between two input elements and are not affected.
- **Calibration covers kernels, and since item 40 the float definitions.** The calibration modules break
  kernels and check that the per-kernel checks reject them. The value checks compare instruction terms
  by `rfl` and never unfold the float arithmetic, so a wrong definition (say `add` computing a
  difference) would pass all of them. `Sol/DefCheck.lean` (item 40) pins the definitions to exact IEEE
  results.

## What is proved

`Sol.EwAdd.every_element`, `Sol.EwSub.every_element`, `Sol.EwMul.every_element` and
`Sol.EwDiv.every_element`, each an instance of `Sol.AddSym.binop_bf16_every_element` (`sol/Sol/AddSymTheorem.lean`). Take a launch with
`R` rows of `n` bf16 elements, `W` windows of 8 elements per row (`n ≤ 8 W`), `T = R W` working
threads and `G` CTAs of 256 threads with `R W ≤ 256 G`. These are the values the builder passes.
For every finished run of the kernel, in any interleaving that TensorLean's grid semantics allows,
element `k` of row `q` (`q < R`, `k < n`) ends equal to `ut(a[q][k], b[q][k])`, where `ut` is the
kernel's arithmetic on two elements (for add, `add.rn.bf16`):

- in a full window (`8 (k/8) + 8 ≤ n`), as one half of the 32-bit output cell at
  `out + 2 q stride_out + 4 (k/2)`, which holds the packed pair of results for the input cells at the
  same offsets in `a` and `b`;
- in the last, partial window, as the 16-bit cell at `out + 2 q stride_out + 2 k`.

The one-input kernels have the same statement with one input (`Sol.Un<Op>.every_element`, instances of
`Sol.UnSym.unop_bf16_every_element` in `sol/Sol/UnSymTheorem.lean`): element `k` of row `q` ends equal to
`ut(a[q][k])`, where `ut` is the kernel's arithmetic on one element (for `sqrt`: convert to fp32,
`sqrt.rn.f32`, round to bf16), and a full window's 32-bit output cell holds `vt` of the 32-bit input
pair. The generator reads `ut` and `vt` off the executor's output, so in these theorems the value is
the kernel's PTX arithmetic; what they establish is that every element of every row gets exactly that
arithmetic on exactly its own input, with no other memory touched. `UnSpecs.lean` then checks that
arithmetic against the reference computation where the table at the top says so. Their
preconditions are the two-input ones without `b` (`UnLaunch` in `sol/Sol/UnSymSound.lean`).

The fp32 kernels (`Sol.Ew<Op>F32.every_element`, `Sol.Un<Op>F32.every_element`, instances of
`Sol.F32.binop_f32_every_element` in `sol/Sol/F32Theorem.lean` and `Sol.F32U.unop_f32_every_element` in
`sol/Sol/F32UTheorem.lean`) have one statement for every element: with `W` windows of 4 elements per
row (`n ≤ 4 W`), element `k` of row `q` ends in the 32-bit output cell at `out + 4 q stride_out + 4 k`,
equal to `ut` of the input elements at the same offsets. In a full window the kernel loads each input
as two 64-bit words and the spec reads the element as the low or high half of the word that holds it;
in the partial window it reads 32-bit cells. Their preconditions (`F32Launch` in
`sol/Sol/F32Sound.lean`, `F32ULaunch` in `sol/Sol/F32USound.lean`) are the bf16 ones with 4-byte
elements: row strides a multiple of 4 elements, row ends `ptr + 4 (T/W) stride + 16 W + 64 < 2^62`.
The broadcast kernels (`Sol.Bc<Op>F32.every_element`, instances of `Sol.F32B.bcast_f32_every_element`
in `sol/Sol/F32BTheorem.lean`) read one element of the second input per row, at `b + 4 q stride_b`:
element `k` of row `q` ends equal to the op on `a[q][k]` and that element, through a per-lane value
function `vf (k % 4)` in a full window and `ut` in the tail window. Their preconditions
(`F32BLaunch` in `sol/Sol/F32BSound.lean`) put no alignment condition on `b` or its stride (any
`stride_b ≥ 0`, so a `[R, 1]` bias with stride 1 is covered) and keep the bf16-style ones for `a` and
the output; `b`'s region `[b, b + 4 (T/W) stride_b + 4)` must end 8 bytes before the output or start 8
bytes after it.

The first-input broadcast kernels (`Sol.Ba<Op>F32.every_element`, instances of
`Sol.F32A.bcastA_f32_every_element` in `sol/Sol/F32ATheorem.lean`) are the same with the two inputs'
roles exchanged: there `a`, `stride_a` name the vector input (the kernel's second argument) and `b`,
`stride_b` the broadcast one (its first argument), and `F32ALaunch` (`sol/Sol/F32ASound.lean`) reads
them from parameters 8, 44 and 0, 40.

The bf16 and fp16 broadcast kernels follow the same pattern on the 16-bit template:
`Sol.Bc<Op>[F16].every_element` (second input broadcast, instances of
`Sol.B16B.bcast_b16_every_element` in `sol/Sol/B16BTheorem.lean`, preconditions `B16BLaunch`) and
`Sol.Ba<Op>[F16].every_element` (first input broadcast, `Sol.B16A.bcastA_b16_every_element`,
`B16ALaunch`). Element `k` of row `q` sits in the 32-bit output cell `o + 2 q so + 4 (k / 2)` in a full
window, equal to `vf ((k % 8) / 2)` of the vector input's cell and the row's broadcast element, and in
the 16-bit cell `o + 2 q so + 2 k` in the tail window. The broadcast input needs no alignment; its
region `[b, b + 2 (T/W) stride_b + 2)` must end 8 bytes before the output or start 8 bytes after it.

The fp32 two-input kernels with both inputs strided (`Sol.Ss<Op>F32.every_element`, instances of
`Sol.F32SS.binss_f32_every_element` in `sol/Sol/F32SSTheorem.lean`) are what the builder compiles when
neither input's stride along the row is 0 or 1. Element `k` of row `q` ends in `o + 4 q so + 4 k`, equal
to `bt` of the input elements at `a + 4 q sa + 4 k ssa` and `b + 4 q sb + 4 k ssb`. The preconditions
(`F32SSLaunch`) align only the output, and each input's region must be 8 bytes clear of the output's.
The bf16 and fp16 versions (`Sol.Ss<Op>.every_element`, `Sol.Ss<Op>F16.every_element`, instances of
`Sol.UsBB.binss_b16_every_element` in `sol/Sol/UsBBTheorem.lean`) read 16-bit elements at
`a + 2 q sa + 2 k ssa` and `b + 2 q sb + 2 k ssb`; a tail element is `bt` of its two input elements, and
each 32-bit store of a full window is `qt` of the four input elements behind it (`UsBBLaunch`).
The bf16 and fp16 versions with a contiguous first input and a strided second input
(`Sol.Mx<Op>.every_element`, `Sol.Mx<Op>F16.every_element`, instances of
`Sol.B16M.binm_b16_every_element` in `sol/Sol/B16MTheorem.lean`) read the first input as 32-bit cells:
each 32-bit store of a full window, at `o + 2 q so + 4 (k / 2)`, is `vt` of the first input's cell at
`a + 2 q sa + 4 (k / 2)` and the second input's elements `2 (k / 2)` and `2 (k / 2) + 1` (element `m` at
`b + 2 q sb + 2 m ssb`); a tail element is `bt` of the first input's element at `a + 2 q sa + 2 k` and the
second input's element `k` (`B16MLaunch`: the first input and the output aligned). The versions with a
strided first input and a contiguous second input (`Sol.Nx<Op>.every_element`, `Sol.Nx<Op>F16.every_element`,
instances of `Sol.B16N.binn_b16_every_element`) are the same kernel with the inputs' parameters
exchanged, stated with the roles exchanged as for fp32: `a` is the contiguous (second) input.
The fp32 three-input kernels with all inputs strided (`Sol.S3<Op>F32.every_element`, instances of
`Sol.F32S3.ternss_f32_every_element` in `sol/Sol/F32S3Theorem.lean`) have the same statement with a
third input `d` (`F32S3Launch`).
The fp32 two-input kernels with a contiguous first input and a strided second input
(`Sol.Mx<Op>F32.every_element`, instances of `Sol.F32M.binm_f32_every_element` in
`sol/Sol/F32MTheorem.lean`) are what the builder compiles when the first input's stride along the row is
1 and the second's is neither 0 nor 1. Element `k` of row `q` ends in `o + 4 q so + 4 k`. In a full
window it equals `vt` of the first input's element at `a + 4 q sa + 4 k` (a half of a 64-bit cell) and
the second input's element at `b + 4 q sb + 4 k ssb`; in a tail window it equals `bt` of the same two
elements. The compiler writes add and mul with the operands in the other order in full windows, so the
proof takes two value functions. The preconditions (`F32MLaunch`) align the first input and the output
as in the contiguous kernel, and the second input's region must be 8 bytes clear of the output's.
The kernels with a strided first input and a contiguous second input (`Sol.Nx<Op>F32.every_element`,
instances of `Sol.F32N.binn_f32_every_element` in `sol/Sol/F32NTheorem.lean`) are the same kernel with
the two inputs' parameters exchanged, and their statement is the one above with the roles exchanged:
`a`, `sa` are the contiguous (second) input's pointer and row stride and `b`, `sb`, `ssb` the strided
(first) input's, so in `vt x y` and `bt x y` the first argument is the second input's element.
The fp32 two-input kernels with two outer dimensions (`Sol.O2<Op>F32.every_element`, instances of
`Sol.F32O.binop_o2_every_element` in `sol/Sol/F32OTheorem.lean`) are what the builder compiles for
inputs contiguous along the row with two outer dimensions of sizes `S0` and `S1`. Row `q` of input `a`
starts at `a + 4 off S0 sa0 sa1 q`, where `off S0 s0 s1 q = (q mod S0) s0 + (q / S0) s1`, and likewise
for `b`. Element `k` of row `q` ends in `o + 4 q so + 4 k`, equal to `ut` of the inputs' elements at
`a + 4 off S0 sa0 sa1 q + 4 k` and `b + 4 off S0 sb0 sb1 q + 4 k` (halves of 64-bit cells in a full
window, 32-bit cells in a tail window). The preconditions (`F32OLaunch`) are the contiguous kernel's
with every pointer 16-byte aligned, every stride a multiple of 4, the largest row offset of each input
inside `2^31`, each input's region 8 bytes clear of the output's, and the output dense across the outer
dimensions (`so1 = S0 so`). The fp32 one-input kernels with two outer dimensions
(`Sol.Q2<Op>F32.every_element`, instances of `Sol.F32Q.unop_o2_every_element` in
`sol/Sol/F32QTheorem.lean`) have the same statement with one input (`F32QLaunch`): element `k` of row `q`
ends in `o + 4 q so + 4 k`, equal to `ut` of the input element at `a + 4 off S0 sa0 sa1 q + 4 k`.

The bf16 and fp16 one-input kernels for a strided input (`Sol.Us<Op>.every_element` and
`Sol.Us<Op>F16.every_element`, instances of `Sol.UsB.unops_b16_every_element` in
`sol/Sol/UsBTheorem.lean`) read each 16-bit input element by itself at `a + 2 q sa + 2 k ss`. In a tail
window element `k` ends in the 16-bit cell `o + 2 q so + 2 k`, equal to `ut` of its input element. In a
full window each 32-bit output cell `o + 2 q so + 4 (k / 2)` holds `pt` of input elements `2 (k / 2)`
and `2 (k / 2) + 1`: for most ops the two single-element results packed, for the ops computed in fp32
the two fp32 results rounded together. The preconditions (`UsLaunch`) align only the output
(`o % 16 = 0`, `so % 8 = 0`), and the input's region `[a, a + 2 (T/W) sa + 16 W ss + 2)` must end 8
bytes before the output or start 8 bytes after it.

The vector-width-1 kernels (`Sol.W1<Op>F32.every_element`, instances of `Sol.V1.v1_f32_every_element`
in `sol/Sol/V1Theorem.lean`, and `Sol.W1<Op>[F16].every_element`, instances of
`Sol.V1H.v1_b16_every_element` in `sol/Sol/V1HTheorem.lean`; for one fp32 input,
`Sol.W1<Op>F32.every_element` from `Sol.V1U.v1u_f32_every_element` in `sol/Sol/V1UTheorem.lean`, and for one
16-bit input `Sol.W1<Op>[F16].every_element` from `Sol.V1HU.v1u_b16_every_element` in
`sol/Sol/V1HUTheorem.lean`; for three inputs `Sol.V1T.v1t_f32_every_element` and
`Sol.V1HT.v1t_b16_every_element` in `sol/Sol/V1TTheorem.lean` and `sol/Sol/V1HTTheorem.lean`) are what the builder compiles when the row
has one element. Each thread `t` computes element `r = t % W` of row `q = t / W` if `r < n`. The
theorem holds for any `n ≤ W`: element `k` of row `q` ends at `o + 4 q so + 4 k` (fp32) or
`o + 2 q so + 2 k` (16-bit), equal to the op's value function on the input elements at the same
offsets. Their preconditions (`V1Launch`, `V1HLaunch`, `V1ULaunch`, `V1HULaunch`, `V1TLaunch`, `V1HTLaunch`) ask only that the output be aligned to its
elements, besides the usual bounds and separation, with regions `[ptr, ptr + size (T/W) stride +
size W)`.

The one-input fp32 kernels for a strided input (`Sol.Us<Op>F32.every_element`, instances of
`Sol.F32S.unops_f32_every_element` in `sol/Sol/F32STheorem.lean`) are what the builder compiles when the
input's stride along the row is neither 0 nor 1. With the same rows, windows and output layout as the
contiguous kernel, element `k` of row `q` ends in the 32-bit cell `o + 4 q so + 4 k`, equal to `ut` of
the 32-bit input element at `a + 4 q sa + 4 k ss`, where `ss` is the input's element step. The
preconditions (`F32SLaunch`) align only the output (`o % 16 = 0`, `so % 4 = 0`); the input pointer and
strides are any nonnegative values that fit, and the input's region `[a, a + 4 (T/W) sa + 16 W ss + 4)`
must end 8 bytes before the output or start 8 bytes after it.

The three-input kernels (`Sol.Tern<Op>F32.every_element`, instances of
`Sol.F32T.ternop_f32_every_element` in `sol/Sol/F32TTheorem.lean`) have the same statement with a
third input; their preconditions (`F32TLaunch` in `sol/Sol/F32TSound.lean`) add the third input's
alignment, bounds and separation from the output.

`Sol.AddSym.binop_bf16_symbolic`, the per-thread form these follow from, also proves that every byte
at least 8 bytes outside the output rows `[out, out + 2 (T/W) stride_out + 16 W)` is unchanged. The
8-byte margin comes from TensorLean's memory model, where one cell can be up to 8 bytes wide.

The spec terms (`vecSpec`, `tailSpec`) apply the op's value functions to input cells at fixed
addresses in the initial memory; a lemma per output position shows that the value the kernel stores
equals them.

## Preconditions (`AddLaunch` in `sol/Sol/AddSymSound.lean`)

- Grid: 256 threads per CTA, `G` CTAs on x, cluster 1, `256 G ≤ 2^31`.
- Shapes are variables: `n`, `W`, `T` and the three row strides are any values with
  `0 ≤ n, T < 2^31`, `1 ≤ W`, `8 W < 2^31`, strides in `[0, 2^31)`.
- Alignment: `a`, `b`, `out` 16-byte aligned, row strides a multiple of 8 elements.
- No overflow: every row end stays below `2^62` and `(T/W)·stride < 2^31`.
- Separation: output rows don't overlap (`n ≤ stride_out`, or there is one row, which is how the
  builder launches a contiguous tensor: outer strides 0). Each input region, counted as
  `[ptr, ptr + 2 (T/W) stride + 16 W)`, ends at least 8 bytes before the output region starts or
  starts 8 bytes after it ends. The kernel only reads inside its rows; the wider bound keeps the
  proof simple and can exceed a tight allocation by up to 32 bytes.
- Initial memory: cells disjoint, at most 8 bytes each, values fit their width.

## Coverage of the elementwise ops (contiguous inputs)

The fp16 instances are `Sol/Ew<Op>F16.lean` and `Sol/Un<Op>F16.lean`, the fp32 ones `Sol/Ew<Op>F32.lean`
and `Sol/Un<Op>F32.lean`. Each op has the same status in bf16 and fp16; the fp16 versions of exp, tanh,
sigmoid and log2 fail the same way as the bf16 ones. maximum, minimum, relu and leaky_relu are proved
in all three dtypes (in bf16 and fp16 with the TensorLean fork, item 27); the other ops below still stop
TensorLean's parser or executor on the same kinds of instruction (`copysign.f32`, calls with `.param`
arguments, integer bit operations on float values; fp32 log1p parses and then stops at one of the
last).


| Op | Status |
|---|---|
| add, sub, mul, div, neg, abs, square, floor, ceil, trunc, round, reciprocal, sqrt | proved, value checked as in the table at the top |
| rsqrt, exp2, hardsigmoid, hardswish | proved for indexing and memory only |
| maximum, minimum, relu, leaky_relu | proved for indexing and memory, value as the select read off the kernel: fp32 with the release, bf16 and fp16 with the TensorLean fork (item 27), whose executors pack two selected 16-bit values into a 32-bit register; the release rejects that pack |
| exp, log, log2, log10, expm1, tanh, sigmoid, silu, elu, softplus | not proved: the executor stops on them; for exp, log2 and tanh, at integer bit operations on float values (`shl`, `shr`, integer `add` on float bits) |
| gelu, gelu_tanh, mish, erf, erfc | not proved: TensorLean's parser rejects `copysign.f32` |
| log1p | not proved: the parser rejects the `.f32` modifier on a bf16 instruction (as in softmax) |
| sin, cos, tan | not proved: the PTX calls a function with `.param` arguments, which the parser rejects |
| fmod, remainder, pow, atan2 | not run: their PTX uses `copysign.f32` (fmod, remainder) or integer bit operations on float values (pow, atan2), which stop the parser or the executor on other ops |
| clamp, addcmul, addcdiv, lerp | fp32: proved (three-input template, vector widths 4 and 1; all three inputs strided, lerp in item 35; some inputs strided and others contiguous, item 34). bf16 and fp16: clamp and addcmul proved at vector widths 8 (contiguous, all three inputs strided, and some inputs strided and others contiguous, with the TensorLean fork, items 32, 33 and 36) and 1; addcdiv and lerp proved in all of those builds once the fork rewrites `add.rn.f32.bf16` and `sub.rn.f32.bf16` (item 37) |
| eq, ne, lt, le, gt, ge | fp32, bf16 and fp16: proved with the TensorLean fork, value checked ("TensorLean fork", items 25 and 26), with either input broadcast (items 28 and 29), and in fp32, bf16 and fp16 with both inputs strided or one contiguous and one strided (items 30 and 31); the release's executor rejects them, and the fork stopped at the byte permute that packs the results until item 25 |
| where | proved with the TensorLean fork in fp32, bf16 and fp16 (item 38), for indexing and memory, value as the select read off the kernel; the release's executor stops on the kernel in both paths |

## Not covered

- Misaligned pointers or strides. The kernel has a path for them (it loads 16-bit halves and packs
  them); TensorLean's executor rejects packing loaded halves, so that path is outside this proof.
- bool tensors, mixed dtypes, and more than one outer dimension (except fp32 one-input and two-input ops with two outer dimensions and a dense output).
- The elementwise ops in the table above that are not proved.
- GEMM, attention and the reductions (the fp32 row sum is proved for one fixed launch with the
  TensorLean fork, for 32-lane and 128-lane teams, and the fp32 L2 norm, L1 norm, row mean, row maximum, row minimum, infinity norm, variance, standard deviation, variance or standard deviation with mean, `any`, `all`, the row maximum and minimum with their index, `argmax` and `argmin` for a 128-lane team, below; the rest are not). They use warp shuffles, barriers and shared memory (the
  reductions), or `mma.sync`, `ldmatrix` and `cp.async` (GEMM, attention), and they loop. TensorLean's
  grid soundness theorem takes a per-thread simulation whose step obligation must hold for every
  shared-memory state, so a value loaded from shared memory after a barrier can't be tied to what
  other threads stored (the fork adds this, "TensorLean fork", item 4); shuffle results enter only as assumed launch-valuation variables. The
  release's own shuffle-kernel proofs claim memory safety, the write frame and value tolerance under
  such assumptions, not an end-to-end value theorem. "Reduction attempt (fp32 row sum)" below lists
  what stopped an end-to-end theorem for one row-sum kernel and what a full extension would take.
- The value gaps listed in the table at the top. `rsqrt` and `exp2` use `.approx` instructions,
  which TensorLean reads as exact functions; their numeric error against torch is not covered.
- The vector path reads inputs as 32-bit cells split into halves (fp32: 64-bit cells split into
  halves) and the tail path as 16-bit cells (fp32: 32-bit cells); the proof does not relate the two
  views of the same bytes.
- TensorLean values float instructions as exact real arithmetic and leaves rounding to its separate
  error analysis. The value claims here are identities between instruction terms (the kernel stores
  the same instruction sequence on the same inputs as the spec), so they carry over to the rounded
  hardware results; the theorems themselves are stated in TensorLean's exact model.
- Trust base: TensorLean's PTX semantics, as in the paper. The PTX is the CuTe DSL's output; the
  proof says nothing about the Python source or the driver's SASS.

## Reduction attempt (fp32 row sum)

Goal: one end-to-end value theorem for one row-sum kernel from the reduction builder. Not reached
with the released TensorLean; the fork reaches it for one launch ("TensorLean fork", item 3). This
section says what stopped it and what a full extension would take.

The kernel: `sum` over the last dimension, fp32 in and out, `inner` mode, vector width 4, a 32-lane
team per row (8 rows per 256-thread block), no split. Without a split the launcher passes grid y = 1.
PTX: `sol/Sol/rowsum_f32_tx32.ptx` (from main 4318cb4, `compile_kernels(sum, (f32,), (f32,), "inner",
4, 32, 1, (1,), 1, 1, False, 0, 0)`). `sol/Sol/RedProbe.lean` parses it with `stmt_of%` and runs
TensorLean's pure executor (`pureExecStmt`, the one the grid value theorem accepts) along fixed branch
choices. It is a diagnostic, not a proof. Each lane loops over its row in windows of 4 elements
(32 windows apart, the loop unrolled by two), adds them up, the warp combines the 32 partial sums with five butterfly shuffles
(`shfl.sync.bfly` with 1, 2, 4, 8, 16), and lane 0 stores the row's sum.

What the probe shows, in order along the kernel:

1. Site 53 (PTX line 82): `div.u32 %r55, %r54, %r4` with `%r4 = nctaid.y << 5`. The executor stops
   at the first use of the quotient. The elementwise proofs handle the same thing for divisors that
   are raw launch parameters (`Sol/NzDiv.lean`, `Sol/NzDiv2.lean`); this one needs the same rewrite for
   a shifted grid dimension, or a launch precondition grid y = 1. Done: `Sol/NzShl.lean` rewrites
   `nctaid.y << 5` to the same nonzero-divisor form (`posTerm32`) and proves the rewrite keeps every
   register's value for grid y in [1, 2^26) (`regMapSound_nzShlRewrite`, standard axioms only). With
   it, no branch pattern `Sol/LoopProbe.lean` tries stops at site 53: those that do not reach the
   loop stop at the head-window packs of item 3 (sites 76, 86, 96 and 113) or at the shuffle (site
   337).
2. The window loop (a `doWhile`, sites 156 to 335). `pureExecStmt` returns `none` on every
   `doWhile`, but TensorLean's value judgment `SymStmt` (in `GridSoundVal.lean`, which the grid
   bridge uses) already has one constructor per loop iteration (`doWhile_step`, `doWhile_base`), so
   a loop could be followed only by unfolding it by hand with its trip count known.
   `Sol/LoopRule.lean` closes that gap, with no `sorry` and no axioms beyond Lean's three:
   `doWhile_iter` takes a loop through any trip count `N ≥ 1` in one step, given the register state
   at each iteration boundary, a `SymStmt` for each body run and the guard's value after each run;
   `doWhile_pure` gets each body run from TensorLean's shipped executor (`pureExecStmt_sound`), so a
   body the executor runs needs no hand proof per iteration. What is still missing for this kernel:
   the executor stops on the loop body when the loop-carried counters are unknown registers (site
   156 needs `%r166`, set before the loop), so the body must be run from the state the code before
   the loop produces. With the item 1 rewrite, 5 of the 64 branch patterns `Sol/LoopProbe.lean` tries
   reach the loop with that state; from it the body runs until the element-by-element branch of its
   range check, where site 183 (PTX line 222) packs a just-loaded word into half of a 64-bit register
   (item 3). So item 3 is needed inside the loop too, or a per-iteration proof that takes one branch
   at a time; and for a trip count that depends on the row
   length, each iteration's run must be derived from the previous one's, which needs a lemma that
   the executor's result commutes with substituting register terms. Rough size: 1,000 to 2,000
   lines for that lemma, plus a few hundred per kernel for its invariant (the running sums equal a
   fold over the windows done so far, and every load stays inside the row). Once items 1 and 3 are done, a
   fixed row length needs no such lemma: `doWhile_pure` applies with each iteration checked by
   evaluation.
3. Head and tail windows (a row that does not start on a 16-byte boundary, or whose end does not
   fall on one). The kernel loads single 32-bit words and packs each into half of a 64-bit register
   whose other half may never have been written (line 105 packs `%r59` and line 126 unpacks `%rd3`,
   neither written before on that path). Later `selp` instructions replace every out-of-range element
   with 0, so the kernel is correct, but the executor rejects reads of unwritten registers and
   packing of loaded halves, the same construct that keeps the elementwise misaligned path out.
   Needed: a rule that tracks a half-defined register and proves the undefined half is always
   replaced before it is added.

   Tried (20 December): a value rule for `pack` that accepts loaded words of any kind. It cannot be
   proved against TensorLean as it stands, and `Sol/PackGap.lean` proves why (standard axioms only).
   TensorLean relates a register's symbolic value to its concrete value by `Val.Agree`: equal, or an
   integer standing for a concrete pair of integral halves. A 32-bit operand whose symbolic value is
   the integer 0 may concretely hold a pair of 16-bit zeros (they agree), and if the other operand is
   a float, the symbolic pack is `.pair (.int 0) x` while the register holds `.pair (.pair 0 0) x`.
   `Val.Agree` has no case that compares two pairs half by half, so no agreement holds
   (`pack_rule_fails`), and the executor's refusal is necessary, not just cautious. A loaded word
   may be an integer (memory holds float bit patterns as integers too), so the corner cannot be
   ruled out from the term.

   The fix is in TensorLean's core: add a half-by-half pair case to `Val.Agree`. Measured in a
   scratch copy (not shipped): that breaks 6 proofs in `StepSoundVal.lean`, of which 5 are routine
   (fixed there) and 1 (`ofVal_eq`) needs a new floating-point lemma, that a code of format F whose
   low half is zero decodes to the value its high half has in a format G whose codes are F's high
   halves (bf16 inside fp32), which TensorLean states in a comment but does not prove; it breaks 1
   proof in `Bridge.lean` (fixed); and in `GridBridge.lean` it makes `valAgree_eq_of_elementOf_gt_one`
   false (a packed store would no longer force the stored value to equal the symbolic one), which
   the memory-read bridge `load_bind_decode_of_rd_agree` uses in every grid theorem, so that bridge
   has to carry agreement element by element instead of equality. The build stops there, so later
   breakage was not measured. After that comes the executor case itself (the existing data-only pack
   proof is about 250 lines). I put this at a day or more of work, beyond the time left; it is the
   next step for the reductions and for the elementwise misaligned path. Update: the fork takes another
   route, a separate pack term; see "TensorLean fork" below.
4. Site 337 (PTX line 388): the first `shfl.sync.bfly`. The probe reaches it on the two short paths
   (row out of range, lane past the row's windows), so it stops there even with no loop. The pure
   executor has no case for warp collectives, and the grid value theorem requires
   `stmtIsNoCollAsync` (no collectives, no async copies) of the whole kernel. TensorLean's concrete
   semantics does define the shuffle exactly (`performCollective` in `WarpStep.lean`: lane `l` gets
   lane `l ^ b`'s value), and its symbolic register file has a butterfly case, but the soundness
   proof does not connect them for values. Needed: a warp-step case in the grid simulation (all 32
   lanes of a warp arrive at the same collective, then each gets its source lane's register) and a
   value rule for the butterfly (after five rounds every lane holds the same sum tree of the 32
   partial sums). Rough size: 3,000 to 6,000 lines, judged against `GridSoundVal.lean` (3,077 lines)
   and `StepVal.lean` (3,466 lines), which this would extend.
   Two pieces are proved here, without `sorry` and with no axioms beyond Lean's three:
   `Sol/ShflBfly.lean` (`bfly_perform`) shows on TensorLean's `performCollective` that when a full
   warp waits at `shfl.sync.bfly.b32 d, a, k, 31, mask` with a constant `0 ≤ k < 32`, lane `l`
   receives lane `l ^ k`'s `a` and nothing else changes; `Sol/ShflTree.lean` (`butterfly_eq_sum`)
   shows that the kernel's five rounds (lane `l` adds lane `l ^ k`'s value to its own, for k = 1, 2,
   4, 8, 16) leave every lane holding the sum of all 32 inputs, in any commutative monoid. What is
   still missing is the step between them: the thread-level `add.f32` semantics on `Val`, and the
   grid simulation that lets a theorem use either fact.
5. The spec. The kernel adds in a fixed order (each lane's windows left to right, pairs within a
   window, then the butterfly tree), which differs from torch's order. A value theorem can state
   "the stored value is this sum tree of the inputs" exactly. Relating that to `torch.sum` needs a
   floating-point error bound for reordered fp32 sums. Rough size: 1,000 to 2,000 lines, or state
   the theorem against the tree and leave the comparison to the GPU checks.

No reduction kernel in the repo avoids collectives, so the loop rule alone does not give an
end-to-end theorem for any of them. The simplest candidate, the `outer` mode with one thread per
output column (fp32 sum, vector width 4, a 32-thread block, no split), loops over the reduced rows
with no shuffles in the loop, but it still broadcasts the shared-memory base with
`shfl.sync.idx` at entry, stores each thread's sums to shared memory and runs `bar.sync` before the
global stores, and its tail loads pack half-defined registers as in item 3.

Other reduction kernels add more. With a team wider than 32 lanes the kernel writes each warp's sum
to shared memory, synchronizes with `bar.sync`, and one warp sums those values. The grid theorem's
step obligation must hold for every shared-memory state, so a load after the barrier can't be tied to
what other threads stored. Needed: a per-phase shared-memory invariant (between barrier `k` and
`k + 1`, these cells hold these values, written by these threads), a race-freedom side condition per
phase, and a barrier case in the grid simulation. Rough size: 3,000 to 5,000 lines. The split mode
adds a second kernel and a cross-kernel workspace contract.

GEMM and attention need everything above and more:

- GEMM: `mma.sync` (fragment layouts per lane: which lane holds which elements of A, B and the
  accumulator), `ldmatrix` (also in `performCollective`), `cp.async` with commit and wait groups
  (asynchronous writes to shared memory that become visible only after a wait), multi-stage
  shared-memory buffers reused across K iterations (barrier phases with an invariant per stage),
  and the K loop. Rough size: 10,000 to 20,000 lines.
- Attention: all of GEMM, plus online softmax (running max and rescaling across key blocks, which
  needs its own loop invariant), `ex2.approx` (TensorLean reads it as an exact function, so an
  error model is also needed), and causal masking. Rough size: 15,000 to 30,000 lines.

These sizes are guesses from the sizes of the TensorLean files that would have to grow, not from a
design. They are meant to separate "a week" from "several months", not to plan against.

Is it impossible? No. Nothing here is beyond what a proof assistant can do, and TensorLean's
concrete semantics already defines shuffles, `ldmatrix` and barriers. What is missing is the bridge
from those semantics to value theorems, which is new metatheory, not more of the elementwise
pattern. The proof generators in this PR can't produce it: each template reuses one soundness
theorem, and these kernels need new soundness theorems first. A reduction end to end is a multi-week
project for someone fluent in TensorLean's internals (the loop rule is the one piece that turned out
small; the half-register pack needs a change to TensorLean's core value relation); GEMM and attention are months. More usage or
GPU credit speeds up the per-kernel part once the theorems exist, but doesn't replace them.

## TensorLean fork (started 20 December)

Devak asked to extend TensorLean. The extension is `tensorlean-fork.patch`, applied to `lean/` after
`tensorlean-divsafe.patch`. It has no `sorry` and no axioms beyond Lean's three. Status so far:

1. Loaded word in half of a 64-bit register ("Reduction attempt", item 3). Instead of changing
   `Val.Agree` (the route item 3 measured), the fork adds a pack term `Fn2.packD`: integer
   concatenation when both halves are integers, the concrete pair when neither is, and no value when
   exactly one is, so the term never claims a value in the corner `Sol/PackGap.lean` exhibits.
   `Reconstruct/StepPackD.lean` proves the executor step (`step_packD_val`). The executor emits it only
   for 64-bit packs and only when asked (`ExecCfg.packD`, off by default), so every existing proof runs
   exactly as before. With it on, the row-sum executor runs the loop body on all 8 loop entries
   `Sol/LoopProbe.lean` finds (before: it stopped at site 183), and every other path stops at the first
   shuffle (site 337).
2. Warp shuffles in the grid theorem ("Reduction attempt", item 4), first part. `SymStmt` gets a shuffle step
   (`instr_shfl`): after an unguarded `shfl.sync` with no predicate output, the destination holds the
   lane's incoming warp value (a valuation variable), and the source operand's term evaluates to the
   lane's outgoing one. The thread simulation is proved sound with it (no thread runs a shuffle alone;
   the warp step does). `CTAAuxSound` gets a CTA-wide invariant (`ctaInv`, `True` by default) so that a
   kernel's warp proof can state that the lanes of each warp have passed the same shuffles. The
   pure-step rule now excludes shuffles. The executor's soundness is restated for any valuation that
   agrees with the grid's off the warp-value variables (`EnvExtends`, `pureExecStmtD_sound`), and
   `CTAAuxSound.ofBflyShfl` (`Reconstruct/WarpBfly2.lean`) proves the warp step for any kernel whose
   only collectives are unguarded full-warp butterfly shuffles: if every lane's incoming warp value
   equals its partner lane's outgoing one, every lane's simulation survives the shuffle.
3. The row sum, end to end, for one fixed launch (`Sol/RowSumTree.lean`, `rowsum_f32_tree`). Launch:
   one CTA of 256 threads, 8 rows of 256 fp32 values at byte 4096 (row stride 256), output at byte
   65536 with stride 1. Statement: in any finished run, output cell `65536 + 4r` holds, for every row
   `r < 8`, the five-step butterfly tree over warp `r`'s 32 lanes, where stage `s+1` of lane `j` is
   `add.f32` of lane `j xor 2^s`'s stage-`s` value and lane `j`'s own, and stage 0 of lane `l` is
   `specP`: four accumulators over columns `4l + k` and `128 + 4l + k`, combined
   `(acc3 + acc1) + (acc2 + acc0)`. That is the order the kernel adds in; the statement fixes it, so,
   as for the elementwise proofs, the identity carries over to the rounded hardware results. Memory more than 8 bytes from the output is unchanged.
   Assumptions: as for the add kernel's fixed launch. What it took:
   - `Sol/RowSumExec.lean`: the path executor run with the fork's settings, under a valuation that
     carries warp values, with a loop that runs once on this launch.
   - `Sol/PathGridD.lean`: the grid assembly with `ofBflyShfl`, and the valuation built from the five
     shuffle stages (`Sol/WarpEnv.lean`), which discharges the shuffle hypotheses.
   - `Sol/RowSumRun.lean`, `Sol/RowSumTheorem.lean`: the per-thread run is symbolic in the thread
     index, so two runs cover all 256 threads (lanes with `tid % 32 = 0` store, the rest do not).
     Branch decisions and constant folding are checked for every thread of a class.
   - `Sol/RowSumCheckT.lean`, `Sol/RowSumCheckF.lean`, `Sol/RowSumCheckS.lean`: Lean's kernel decides
     the two runs, their reads and stores, and the shuffle stages (about 20 seconds each).
   - `Sol/RowSumFinal.lean` (`rowsum_f32_fixed_launch`) and `Sol/RowSumTree.lean` state the result.
   `Sol/RowSumCalib.lean` fails by design: with the last shuffle's lane mask changed from 16 to 8, or
   the 16-byte load in the window loop moved 16 bytes, the checks the proof relies on are false.
   Not covered: launches other than this one (the proof is per launch, as the add kernel's is).
   Barriers with shared memory: items 4 and 5.

4. Shared memory and barriers in the grid theorem (`Reconstruct/ShMem.lean`,
   `Reconstruct/WarpShared.lean`). `SymStmt` gets three steps: an unguarded 32-bit `ld.shared`
   (afterwards the destination holds the lane's incoming shared value, a valuation variable, and
   another variable holds the address), a 32-bit `st.shared` (variables hold its address and the
   stored value) and `bar.sync` (no change). The thread simulation's step takes a new premise,
   `ShLoadAt`: a shared load reads the value the valuation gives it. The CTA proof supplies it through
   a new field, `CTAAuxSound.thread_sh`. The pure-step rule now excludes 32-bit shared loads, shared stores
   and barriers, and the executor runs the three instructions when it is given their terms
   (`ExecCfg.ldsh`, `ExecCfg.stsh`). `CTAAuxSound.ofShared` proves the CTA obligation for any kernel
   whose collectives are full-warp butterfly shuffles, full-warp broadcasts from lane 0
   (`shfl.sync.idx` with lane 0 and clamp 31) and `bar.sync`, with 32-bit shared accesses. Its
   CTA-local invariant is `ShDes D`: every shared cell holds the value `D` designates for it. A store
   keeps the invariant when it writes its cell's designated value, and a load then reads its cell's
   designated value. A barrier changes no data: the warp performs it together, and the release is the
   thread simulation's `bar_resume`. Limit: `D` gives each cell one value for the whole run. A kernel
   that writes a cell again after a barrier needs `D` indexed by barrier phase (the per-phase
   invariant), which is not built. No Sol kernel needs it: the reduction builder's inner and outer
   kernels each run one `bar.sync` and write each shared cell once (`src/sol_kernels/reduction.py`).
5. The 128-lane row sum, end to end, for one fixed launch (`Sol/RowSum2Tree.lean`,
   `rowsum128_f32_tree`). The kernel: the same reduction builder with a 128-lane team per row (2 rows
   per 256-thread block). Each warp reduces with five butterflies, lane 0 of each warp stores its
   warp's sum in shared memory, `bar.sync`, each lane loads one of its team's four warp sums, and two
   more butterflies combine them. The shared base comes from a lane-0 broadcast. Launch: one CTA,
   2 rows of 1024 fp32 values at byte 4096 (row stride 1024), output at byte 65536 with stride 1.
   Statement: in any finished run, output cell `65536 + 4r` holds, for each row `r < 2`,
   `(W(4r) + W(4r+1)) + (W(4r+2) + W(4r+3))`, each `+` the kernel's `add.f32`, where `W(m)` is warp
   `m`'s five-step butterfly sum (as in item 3) of the per-lane partial sums `specP2`: four
   accumulators over columns `4l + k` and `512 + 4l + k`, combined `(acc3 + acc1) + (acc2 + acc0)`.
   Memory more than 8 bytes from the output is unchanged. Assumptions: as in item 3. What it took:
   - `Sol/WarpEnv2.lean`: valuations built from a list of exchange steps, each a lane's own value or
     one pulled from another lane. That covers shuffles, the broadcast and shared loads.
   - `Sol/PathGridSh.lean`: the grid assembly with `ofShared`, with executor settings per thread.
   - `Sol/RowSum2Run.lean`, `Sol/RowSum2Theorem.lean`: three lane classes (`tid % 128 = 0` stores to
     shared memory and writes the output, the other `tid % 32 = 0` store to shared memory, the rest
     do neither). Each cell's designated value is what its storing lane stores.
   - `Sol/RowSum2Check0.lean`, `Sol/RowSum2Check1.lean`, `Sol/RowSum2Check2.lean`,
     `Sol/RowSum2CheckS.lean`: Lean's kernel decides the three runs and the exchange steps (about 30
     seconds each).
   - `Sol/RowSum2Final.lean` (`rowsum128_f32_fixed_launch`) and `Sol/RowSum2Tree.lean` state the result.
   `Sol/RowSum2Calib.lean` fails by design: with the shared load's address mask changed from 12 to 8
   (lanes load the wrong warps' sums), or the second butterfly after the barrier changed from lane
   mask 2 to 1, the checks the proof relies on are false.
   What it does not show: the theorem is about runs that finish. TensorLean treats a load of shared
   memory that no store has written as undefined behavior, so a run in which a load comes before its
   store does not finish, and the theorem says nothing about it. The proof does not use the barrier:
   with `bar.sync` deleted, the executor still runs all three lane classes and the same checks pass
   (checked by running them, not proved). So the theorem does not show that the barrier is needed,
   that every run finishes, or that the kernel is free of races; that is a separate theorem, not
   attempted.

6. The 128-lane fp32 L2 norm (`norm2`), end to end, for the same launch (`Sol/N2Tree.lean`,
   `norm2_128_f32_tree`). The kernel is the row-sum kernel with each element squared by `fma` and a
   final `sqrt.rn.f32` (dumped with the same settings: vector width 4, 128-lane team, sm_120a). The
   proof is item 5's files with the kernel's body swapped in (`Sol/N2Probe.lean`, `N2Run`,
   `N2Theorem`, `N2Check0` to `N2Check2`, `N2CheckS`, `N2Final` build unchanged from the row sum's).
   Only the statement differs: output cell `65536 + 4r` holds
   `sqrt((W(4r) + W(4r+1)) + (W(4r+2) + W(4r+3)))`, where each lane's partial value is four
   accumulators `fma(x, x, acc)` over columns `4l + k` and then `512 + 4l + k`, starting from +0.0,
   combined `(acc3 + acc1) + (acc2 + acc0)`. `Sol/FoldC3.lean` adds constant folding inside `fma`
   terms, which the per-lane check needs. `Sol/N2Calib.lean` fails by design: with one step changed
   from `fma(x, x, acc)` to `fma(x, 1.0, acc)`, or the `sqrt` replaced by a `mov`, the checks are
   false. Same limits as item 5.
7. The 128-lane fp32 row mean (`mean`), end to end, for the same launch with the count parameter
   (fp32 1024.0 at byte 32) added (`Sol/MeanTree.lean`, `mean128_f32_tree`). The kernel is the
   row-sum kernel with a final `rcp.rn.f32` of the count and a `mul.f32`. The proof is item 5's
   files with the body, the seventh parameter and the shifted sites (`Sol/MeanProbe.lean`, `MeanRun`,
   `MeanTheorem`, `MeanCheck0` to `MeanCheck2`, `MeanCheckS`, `MeanFinal`). Statement: output cell
   `65536 + 4r` holds `rcp(1024.0) * ((W(4r) + W(4r+1)) + (W(4r+2) + W(4r+3)))`, with item 5's
   `W`. `Sol/MeanCalib.lean` fails by design: with the `mul.f32` replaced by a `mov` (the sum is
   stored), or `rcp.rn.f32` replaced by `rcp.approx.f32`, the output check is false. Same limits as
   item 5.
8. The 128-lane fp32 L1 norm (`norm1`), end to end, for the same launch as item 5
   (`Sol/N1Tree.lean`, `norm1_128_f32_tree`). The op's combine is `s + |x|`, so the kernel combines
   elements, accumulators and lanes as `a + |b|`. The proof is item 5's files with the body and the
   sites (`Sol/N1Probe.lean`, `N1Run`, `N1Theorem`, `N1Check0` to `N1Check2`, `N1CheckS`,
   `N1Final`); the tree statement takes the new combine. Statement: output cell `65536 + 4r` holds
   `(W(4r) + |W(4r+1)|) + |W(4r+2) + |W(4r+3)||`, where `W(m)` is warp `m`'s five-step butterfly,
   each step `own + |partner|`, of the per-lane values: four accumulators
   `(0 + |x(4l+k)|) + |x(512+4l+k)|`, combined `(|acc2| + acc0) + |(|acc3| + acc1)|`.
   `Sol/N1Calib.lean` fails by design: with one element's `abs` dropped (the per-lane check), or the
   `abs` of the partner in the last combine dropped (the output check), the checks are false. Same
   limits as item 5.
9. The 128-lane fp32 row maximum (`amax`), end to end, for the same launch as item 5
   (`Sol/AMaxTree.lean`, `amax128_f32_tree`). Two things differ from the sums. Each lane's loop runs
   twice on this launch, so the runs use `Sol/PathExecL.lean`: `pathExecL` repeats a loop until its
   exit guard is decided false (at most `fuel` times), and `pathExecL_sound` derives the loop with
   TensorLean's `SymStmt.doWhile_step` and `doWhile_base`; `Sol/PathGridShL.lean` is the grid
   assembly for it. And the combine is the kernel's NaN-propagating maximum `M a b`: `setp.nan.f32`
   on `b`, `setp.le.f32 a b` and two `selp.f32`, giving `b` if `b` is NaN, else `b` if `a <= b`, else
   `a`. Statement: output cell `65536 + 4r` holds `M(M(W(4r), W(4r+1)), M(W(4r+2), W(4r+3)))`, where
   `W(m)` is warp `m`'s five-step butterfly, each step `M(own, partner)`, of the per-lane values: four
   accumulators `M(M(-inf, x(4l+k)), x(512+4l+k))`, combined `M(M(acc0, acc2), M(acc1, acc3))`.
   `Sol/FoldC3.lean` now also folds constants inside `selp`. `Sol/AMaxCalib.lean` fails by design:
   with one accumulation step's `setp.le` changed to `setp.ge` (the per-lane check), or the NaN test
   of the last combine changed from `setp.nan` to `setp.num` (the output check), the checks are
   false. The class-0 kernel check (`Sol/AMaxCheck0.lean`) needs about 7.5 GB, so build it alone:
   the max's term repeats its first operand, so the terms are larger than the sums'. Same limits as
   item 5.
10. The 128-lane fp32 row minimum (`amin`), for the same launch (`Sol/AMinTree.lean`,
   `amin128_f32_tree`). Its kernel differs from `amax`'s only in the comparison (`setp.ge.f32`) and
   the start value (+inf), and its files are item 9's with those two changes. Statement: item 9's,
   with `M` the NaN-propagating minimum (`b` if `b` is NaN, else `b` if `a >= b`, else `a`).
   `Sol/AMinCalib.lean` fails by design (one step's `setp.ge` changed to `setp.le`; the last NaN test
   changed to `setp.num`). Same limits as item 5.
11. The 128-lane fp32 infinity norm (`norm_inf`), for the same launch (`Sol/NInfTree.lean`,
   `norminf128_f32_tree`). Its kernel is `amax`'s with `abs.f32` on each element and +0.0 as the
   start value, and its files are item 9's with those changes and its sites. Statement: item 9's,
   with accumulators `M(M(+0.0, |x(4l+k)|), |x(512+4l+k)|)`. `Sol/NInfCalib.lean` fails by design
   (one element's `abs` dropped; the last NaN test changed to `setp.num`). Same limits as item 5.

12. The 128-lane fp32 row variance (`var`, correction 1.0), end to end, for the same launch with the
   correction as a seventh parameter (`Sol/VarTree.lean`, `var128_f32_tree`). The kernel keeps a
   Welford state (count, mean, sum of squared deviations) per lane, so it shuffles three values per
   butterfly and passes three values through three shared buffers. What it took:
   - `Sol/VarTheorem.lean`: the shared-memory part of item 5 for any number of stores and loads.
     Every (store, storing lane) pair writes its own cell (kernel-decided), each load pulls one
     store's value, and a cell's designated value is what its pair stores.
   - `Sol/Fill.lean`: templates with holes. `fill_congr`: filling a closed template with arguments of
     equal value gives equal values; `closed_env`: a term with no variables does not depend on the
     valuation.
   - `Sol/VarTpl.lean`: the kernel's Welford steps as templates, operand order included: the
     per-element update `updT` (`n + 1`, `m + (x - m) / n'`, `fma (x - m, x - m', M2)`), the two merge
     levels, the butterflies before and after the barrier, and the output `M2 / max (n - 1, 0)`.
   - `Sol/VarTree.lean`: the kernel's terms match the templates one butterfly at a time, and each
     lane's state matches `specP` on all 256 threads (both kernel-decided).
   Statement: output cell `65536 + 4r` holds the value of `varOut r`, a term with no variables built
   from the row's elements by those steps; its value depends only on the initial memory.
   `Sol/VarCalib.lean` is the calibration: one update's `div` changed to `mul`, and the correction
   added instead of subtracted. Same limits as item 5.

13. The 128-lane fp32 row standard deviation (`std`, correction 1.0), for the same launch
   (`Sol/StdTree.lean`, `std128_f32_tree`). Its kernel is `var`'s with a `sqrt.rn.f32` before the
   store, and its files are item 12's with that change; the sites are the same. Statement: output cell
   `65536 + 4r` holds the value of `stdOut r = sqrt (varOut r)`. `Sol/StdCalib.lean` fails by design
   (one update's `div` changed to `mul`; the `sqrt` replaced by a `mov`). Same limits as item 5.

14. The 128-lane fp32 row variance and mean (`var_mean`, correction 1.0), end to end, for the same
   launch with a second output: the variance at byte 65536 and the mean at byte 69632, each with
   stride 1, and the row length 1024.0 and the correction as fp32 parameters (`Sol/VMTree.lean`,
   `varmean128_f32_tree`). The kernel keeps a plain sum beside the Welford state, so each lane holds
   four values, each butterfly shuffles four, and four shared buffers carry them. What it took:
   - `Sol/VMTheorem.lean` and `Sol/VMFinal.lean`: item 12's files with two output writes per team.
     Each write is decided to run at its own base plus `4 (j / 128)`, and the one-writer, read and
     frame conditions are proved for both.
   - `Sol/VMTpl.lean`: the four-value templates, read off the kernel. The plain sum's operand order
     differs between the merge levels and the butterflies, so the first butterfly has its own
     template, and the last butterfly computes no mean, only the sum the mean needs.
   Statement: output cells `65536 + 4r` and `69632 + 4r` hold the values of `varOut r` and
   `meanOut r = rcp (1024.0) * s`, terms with no variables built from the row's elements by those
   steps. `Sol/VMCalib.lean` fails by design (one update's `div` changed to `mul`; one element
   subtracted from the plain sum; the mean's `rcp` replaced by a `mov`). Same limits as item 5.

15. The 128-lane fp32 row standard deviation and mean (`std_mean`), for item 14's launch
   (`Sol/SMTree.lean`, `stdmean128_f32_tree`). Its kernel is `var_mean`'s with a `sqrt.rn.f32` on the
   variance before the store, and its files are item 14's with that change; the sites are the same.
   Statement: output cells `65536 + 4r` and `69632 + 4r` hold the values of
   `stdOut r = sqrt (varOut r)` and `meanOut r`. `Sol/SMCalib.lean` fails by design (one element
   subtracted from the plain sum; the `sqrt` replaced by a `mov`). Same limits as item 5.

16. Predicate `and`, `or` and `not` over float comparisons (`PtxSem/Symbolic/MetaTheory/StepSoundVal.lean`,
   `step_pbin_val`, `step_pnot_val`). The release's value stepper (`stepInstrVal`) and pure executor
   (`pureStepInstr`) take `and.pred`, `or.pred` and `not.pred` only when the result is an integer-only
   term, so they stop where a kernel combines a float comparison with another predicate (the
   max-with-index kernel, at its first element: `x` is NaN and the running value is not, or the
   index is smaller). Any term that reads as a boolean now passes: `readsVal_pbin` shows that the
   term `SymTerm.mk2` builds reads as `exec`'s value of the operation on its operands' values,
   through every simplification `mk2` makes (a constant operand, an operand not modelled), and
   `readsVal_pnot` does the same for `not`. Both executors' cases and both soundness theorems'
   cases now use these lemmas. `Reconstruct/FinalValue.lean` also needed the `packD` case that the
   earlier pack rule (item 1) left out; nothing in `sol/` imports it, so the earlier re-checks
   missed it. The whole library builds (4025 jobs). This is not yet enough for the max-with-index
   kernel: it compares the running index, which depends on the data, with `setp.lt.s32`, and the
   integer comparison step still takes integer-only operands. A step for integer comparisons of
   data-dependent integers is the next piece (item 20).

17. Byte store of a 16-bit register (`PtxSem/Symbolic/MetaTheory/GridSoundVal.lean`, `SymStmt.instr_st8`).
   A bool output is written as `st.global.b8 [a], %rs` from a 16-bit register; the release's
   executors take a store only when the register's width is the store's, and stop there. The new
   rule takes this case and writes the register's low byte, the term `trunc8Fn x`
   (`cvt.u8.u16`). `fn1_evalVal_trunc8` shows that the term's value agrees with the byte the
   semantics stores (`Val.chop`), as the release's `fn1_evalVal_trunc16` does for 16 of 32 bits.
   Both executors (`symExecStmt`, `pureExecStmtD`) and their soundness theorems take the case.

18. The 128-lane fp32 `any` with a bool output, for the same launch with the output at byte 65536,
   stride 1 (`Sol/ANTree.lean`, `any128_f32_tree`). Each lane keeps 1.0 once it has seen a nonzero
   element and 0.0 before (`setp.neu` and `selp`), and the kernel combines lanes with its max
   (`setp.le` and `selp`, with a NaN test after the first butterfly). Its files are item 14's with
   one value per lane, one shared buffer and one byte write per team. Statement: output byte
   `65536 + r` holds the value of `anyOut r`: the combined value, the kernel's `cvt.rzi.u16.f32`,
   and the low byte. `Sol/ANCalib.lean` fails by design (one element tested with `setp.eq`; the
   convert's rounding changed to `rni`). A first mutant at line 163 did not fail: that test is in
   the path for a row that does not start on a 16-byte boundary, which this launch does not run,
   so the mutant is in the main loop's test (line 345). Same limits as item 5.

19. The 128-lane fp32 `all` with a bool output, for item 18's launch (`Sol/ALTree.lean`,
   `all128_f32_tree`). Its kernel is `any`'s with 1.0 as the start value, 0.0 for a zero element
   (`setp.eq`), and the min (`setp.ge`); the sites are the same, and its files are item 18's with
   those templates. `Sol/ALCalib.lean` fails by design (the main loop's test changed to
   `setp.neu`; the convert's rounding changed to `rni`). Same limits as item 5.

20. Integer comparison of any values (`PtxSem/Symbolic/MetaTheory/StepSoundVal.lean`, `step_setp_val`).
   The release takes `setp` on integers only where the whole result is an integer-only term, so it
   stops where a kernel compares an index that depends on the data (max with index: `setp.lt.s32`
   on the running index, which a `selp` over a float comparison chose). `setpOut` is what `exec`
   computes from two values (both operands' bits, else the float-code comparison), `scratch_setp`
   and `fn2_evalVal_setp_scratch` show the term's value is the same computation, and
   `setpOut_agree` carries it across `Val.Agree`, so the comparison's term reads as the run's
   predicate for any operands. Both executors now take every `setp`.

21. Signed widening integer conversion of any value (`step_cvt_sext_val`). The release converts
   between integer types only for a total integer operand; the index output is
   `cvt.s64.s32` of the data-chosen index. For a signed conversion to a wider type whose source
   register is the source type's width, the term is kept as the conversion of its operand
   (`Fn1.cvtData`), and `exec_cvt_sext_eq` and `exec_cvt_sext_next` show that `exec` sign-extends the
   operand's bits, whatever kind of value it holds. Both executors take it where the operand is no
   total integer even with every variable but the warp values taken as one (`notWarpVar`), so the
   release's case still decides every operand it decided before.

22. Named values (`sol/Sol/LetVars.lean`, outside the fork). A symbolic run keeps each register's
   value as a term, and the max kernel's step reads its running state three or four times, so the
   terms grow exponentially: before the first butterfly a lane's state was about 250,000 nodes and
   after five butterflies past 10 million. The recording run now names every data-dependent `selp`
   result by a variable that every lane defines as that term (a `Stg.own` step), and the checked
   run replaces the term by the variable (`letRep`); `letRep_sound` shows the variable reads as the
   same register value, so `pathExecL_sound` applies unchanged. The largest term is then 214 nodes.
   Only `selp` terms are looked up, which keeps the kernel's checks at about 90 s and 13.5 GB each.

23. The 128-lane fp32 row maximum with its index (`max` along a row, int64 index), for the same
   launch with the values at byte 65536 (stride 1, 4 bytes) and the indices at byte 69632 (stride 1,
   8 bytes) (`Sol/MXFinal.lean`, `max128_f32_fixed_launch`, and `Sol/MXTree.lean`,
   `max128_f32_tree`). Each lane keeps four (value, index) slots over two iterations, merges them,
   and the team merges through five butterflies, shared memory, a barrier and two more butterflies.
   The merge takes the second state when its value is NaN and the first's is not or has a larger
   index, or its value is larger, or the values are equal and its index is smaller (the kernel's
   `setp.nan`, `setp.num`, `setp.gt`, `setp.eq`, `setp.lt.s32` and `selp`). Statement: output cell
   `65536 + 4 r` holds the value of `(team r).1`, and cell `69632 + 8 r` the int64 conversion of
   `(team r).2`, where `team` is that merge tree over the row's 1024 elements in the kernel's order;
   `Sol/MXTreeChk.lean` checks every named value, shuffle, shared load and output term against it
   at all 256 lanes. The launch theorem handles a 4-byte and an 8-byte output (`writeOk` takes a
   width). `Sol/MXCalib.lean` fails by design: the index comparison reversed in the first
   butterfly, the value comparison reversed in slot 0's step, and the index `selp`'s operands
   swapped. Same limits as item 5.

24. The 128-lane fp32 row minimum with its index, `argmax` and `argmin` (int64 index), same launch
   and steps as item 23. `min` with index (`Sol/MNFinal.lean`, `min128_f32_fixed_launch`;
   `Sol/MNTree.lean`, `min128_f32_tree`) is item 23's kernel with `setp.lt` for `setp.gt` and +inf
   for -inf, with the same two outputs. `argmax` (`Sol/AGFinal.lean`, `argmax128_f32_fixed_launch`;
   `Sol/AGTree.lean`, `argmax128_f32_tree`) and `argmin` (`Sol/AI*.lean`, `argmin128_f32_*`) store
   only the index, at byte 65536 (stride 1, 8 bytes), so the launch theorem has one 8-byte write.
   For these two the compiler wrote the last merge, whose value is never used, as a chain of index
   selects (`setp.eq`, then `setp.gt` or `setp.lt`, then `setp.num` and `setp.lt.s32`, then
   `setp.nan`); the tree theorem states that merge as `mF`, and `mF_eq` proves that `mF` picks the
   same index as the plain merge (`mB`) whenever the five comparisons give predicate values.
   `Sol/MNCalib.lean`, `Sol/AGCalib.lean` and `Sol/AICalib.lean` fail by design with item 23's three
   mutations on each kernel. No fork change: the new modules use items 20 to 22 as they stand.

25. Byte permutes and the fp32 comparison kernels (`eq`, `ne`, `lt`, `le`, `gt`, `ge`, contiguous inputs,
   bool output). The kernel computes each comparison as a 0 or 1 with `selp`, and in a full window packs
   four of them into one 32-bit word with two byte permutes (`prmt.b32`, selectors 0x3340 and 0x5410)
   that it stores at once; the tail stores one byte per element. The release has no value-level `prmt`
   step. The fork adds one (`step_prmt_val`) for operands whose terms are integer-valued
   (`SymTerm.intValued`: constants, and `selp` and `prmt` of such terms, `SymTerm.intValued_eval`), in both
   executors (`stepInstrVal`, `pureStepInstr`). With the fork as it stood after item 24, the eq kernel's
   screen (`Sol/CmpScreen.lean`) got past the `selp` and stopped at the first `prmt`; with the new step
   it runs end to end. `Sol/Cmp*.lean` is the fp32 two-input template (`Sol/F32*.lean`) adapted to
   a 1-byte output: the output row starts at `o + q so`, the full window's word at `o + q so + 4 r`
   (the kernel's `(x + 3) & -4`, `CmpEval.e67`) and tail byte `j` at `o + q so + 4 r + j`; the
   preconditions ask the output pointer and row stride to be multiples of 4 (`CmpLaunch.o4`, `so4`).
   `cmp_f32_symbolic` and `cmp_f32_every_element` state that each full window's word holds the four
   comparisons of the window's inputs, element `j` in byte `j` (`vecSpec`), and each tail byte the
   comparison of its two inputs (`tailSpec`); `pack4_val` and `byte_val` give those values as integers
   (byte `j` is 1 where the comparison gives 1, else 0). The comparison is the kernel's own `setp`
   (`setp.eq.f32`, `setp.neu.f32`, `setp.lt.f32`, `setp.le.f32`, `setp.gt.f32`, `setp.ge.f32`) in
   TensorLean's semantics. `Sol/CmpOps.lean` checks the six kernels' paths (`decide`);
   `Sol/CmpCalib.lean` fails by design (the eq kernel against `ne`'s comparison, the packed word's halves
   swapped, a tail byte stored one place too far).

26. The bf16 and fp16 comparison kernels (same six ops, contiguous inputs, bool output), no fork change.
   The kernel reads 8 elements per window as four 32-bit words per input and stores two packed words
   with one vector store (`st.global.v2.b32` at the kernel's `(x + 7) & -8`); the tail stores one byte per
   element, up to 7. `Sol/Cmp16*.lean` is item 25's template with 16-bit inputs (`A = a + 2 q sa`, halves
   of 32-bit cells) and windows of 8: output word `j < 2` at `o + q so + 8 r + 4 j` holds the comparisons
   of elements `8 r + 4 j` to `8 r + 4 j + 3` (`cmp_b16_symbolic`, `cmp_b16_every_element`); the
   preconditions ask the output pointer and row stride to be multiples of 8 and the input strides of 8
   elements (`Cmp16Launch`). `Sol/Cmp16Ops.lean` checks the twelve kernels' paths, and
   `Sol/Cmp16Calib.lean` fails by design with item 25's three mutations on the bf16 eq kernel.

27. Packing two selected 16-bit values (`Reconstruct/StmtCert.lean`, `Reconstruct/PureCert.lean`,
   `isSelpHead`). The 16-bit maximum, minimum, relu and leaky_relu kernels pick each result with
   `selp.b16` and store two per 32-bit word after `mov.b32 %r, {%rs, %rs}`. The release packs two
   halves only when both are float results (`isDataNonIntTerm`), so it stops there. Both executors now
   store a pack of two `selp` terms as `Fn2.packD`, the pack of any two values, whose step
   (`step_packD_val`) the fork already proved for 64-bit packs (item 1). It is limited to choices so
   that the kernels' unaligned-load branch, which packs two loaded halves, still stops the executor as
   before, and the existing proofs, which take the aligned branch there, see the same terms. With it,
   the existing 16-bit templates (`AddSym`, `B16B`, `B16A`, `SsB`, `MxB`, `NxB`, `UnSym`, `UsB`) take the
   32 kernels unchanged, from the same generators (`Sol/Ew*`, `Sol/Bc*`, `Sol/Ba*`, `Sol/Ss*`, `Sol/Mx*`,
   `Sol/Nx*`, `Sol/Un*`, `Sol/Us*` for maximum, minimum, relu and leaky_relu): indexing and memory are
   proved, and the stored value is the kernel's select (for maximum, `isnan(b) ? b : (a <= b ? b : a)`
   on each half). `Sol/Sel16Calib.lean` fails by design (one vector-lane select's operands swapped in
   bf16 maximum; bf16 maximum checked against minimum's values; bf16 relu against leaky_relu's).

28. The fp32 comparison kernels with one input broadcast along the row (row stride 0), no fork
   change. Each full window loads four elements of the other input and the row's one element of the
   broadcast input, and the tail loads that element again for each byte it stores.
   `Sol/CmpB*.lean` (second input broadcast) and `Sol/CmpA*.lean` (first input broadcast) are item 25's
   template with the broadcast input's per-window address replaced by its row pointer, as the fp32
   broadcast templates (`Sol/F32B*.lean`, `Sol/F32A*.lean`) do for the value kernels; the output's
   address terms are item 25's. The full window's word holds the comparisons of the
   window's four elements with the broadcast element, element `j` in byte `j`, and each tail byte the
   comparison of its element with it, in the kernel's operand order (`cmp_f32_symbolic`,
   `cmp_f32_every_element` in each namespace). The preconditions are item 25's (`CmpLaunch`), which
   still ask the broadcast pointer for 16-byte alignment, as the fp32 broadcast templates do.
   `Sol/CmpBOps.lean` and `Sol/CmpAOps.lean` check the twelve kernels' paths (`decide`);
   `Sol/CmpBCalib.lean` and `Sol/CmpACalib.lean` fail by design with item 25's three mutations on
   each build's eq kernel.

29. The bf16 and fp16 comparison kernels with one input broadcast along the row, no fork change.
   `Sol/Cmp16B*.lean` (second input broadcast) and `Sol/Cmp16A*.lean` (first input broadcast) are
   item 26's template adapted the way item 28 adapts item 25's: the broadcast input is one 16-bit
   element per row at its row pointer, read once per full window and once per tail byte. Each of the
   two output words of a full window holds the comparisons of four elements of the other input with
   the broadcast element (`cmp_b16_symbolic`, `cmp_b16_every_element` in each namespace). The
   preconditions are item 26's (`Cmp16Launch`), including 16-byte alignment of the broadcast pointer.
   `Sol/Cmp16BOps.lean` and `Sol/Cmp16AOps.lean` check the 24 kernels' paths (`decide`);
   `Sol/Cmp16BCalib.lean` and `Sol/Cmp16ACalib.lean` fail by design with item 26's three mutations
   on each build's bf16 eq kernel. The template modules were built by matching the executor's terms
   structurally between builds (a node of one build and a node of the other match when their fully
   expanded terms are equal) and renaming the existing lemmas to the new nodes; every lemma is then
   re-proved by Lean.

30. The fp32 comparison kernels with strided inputs, no fork change: both inputs strided
   (`Sol/CmpSS*.lean`), the first input contiguous and the second strided (`Sol/CmpMx*.lean`), and the
   first strided and the second contiguous (`Sol/CmpNx*.lean`). A strided input is read one 32-bit
   element at a time at `row + 4 k ss` for element `k` and element stride `ss` (the kernel's last
   parameters), four reads per full window and one per tail byte; a contiguous input is read as in item
   25 (two 64-bit halves per full window, with the 16-byte alignment branch decided by the
   preconditions). `CmpSS` is item 25's template with each input's window address replaced by the
   strided addresses (proved from the kernel's `mul.lo.s64`, `shl` and step `add` terms, for every
   stride below 2^31, zero included); `CmpMx` combines item 25's contiguous lemmas with `CmpSS`'s
   strided ones, and `CmpNx` is `CmpMx` with the inputs' roles exchanged (its terms are `CmpMx`'s
   with parameters 0 and 8, and 40 and 44, swapped, matched structurally). Each full window's word
   holds the comparisons of elements `4 r` to `4 r + 3` of the two rows, element `j` in byte `j`, and
   each tail byte its element's comparison, in the kernel's operand order (`cmp_f32_symbolic`,
   `cmp_f32_every_element` in each namespace). The preconditions (`CmpLaunch` in each `Sound` file)
   bound each strided row's reads below `row + 4 (4 W) ss + 64 < 2^62` and put the output at least 12
   bytes past `row + 4 (4 W) ss` (item 25 asks 8 bytes past the row's window block; a strided read can
   end 4 bytes past `row + 4 (4 W - 1) ss`, which with stride 0 is the row pointer itself); the strided
   input's pointer needs no alignment. `Sol/CmpSSOps.lean`, `Sol/CmpMxOps.lean` and
   `Sol/CmpNxOps.lean` check the 18 kernels' paths (`decide`); `Sol/CmpSSCalib.lean`,
   `Sol/CmpMxCalib.lean` and `Sol/CmpNxCalib.lean` fail by design with item 25's three mutations on
   each build's eq kernel.

31. The bf16 and fp16 comparison kernels with strided inputs, no fork change: both inputs strided
   (`Sol/Cmp16SS*.lean`), the first contiguous and the second strided (`Sol/Cmp16Mx*.lean`), and the
   first strided and the second contiguous (`Sol/Cmp16Nx*.lean`). These are item 30's three templates
   built on item 26's: a strided input is read one 16-bit element at a time at `row + 2 k ss`, eight
   reads per full window and one per tail byte, and a contiguous input as in item 26 (four 32-bit words
   per full window, with the 16-byte alignment branch decided by the preconditions). Each full window's
   two output words hold the comparisons of elements `8 r` to `8 r + 7` of the two rows, element `k` in
   byte `k % 4` of word `k / 4`, and each tail byte its element's comparison (`cmp_b16_symbolic`,
   `cmp_b16_every_element` in each namespace). The preconditions (`Cmp16Launch` in each `Sound` file)
   bound each strided row's reads below `row + 2 (8 W) ss + 64 < 2^62` and put the output at least 10
   bytes past `row + 2 (8 W) ss`; the strided input's pointer needs no alignment. `Cmp16NxTheorem`'s terms
   are `Cmp16MxTheorem`'s with the inputs' parameters swapped, as for item 30. `Sol/Cmp16SSOps.lean`,
   `Sol/Cmp16MxOps.lean` and `Sol/Cmp16NxOps.lean` check the 36 kernels' paths (`decide`; these three
   modules raise Lean's elaboration budget, `maxHeartbeats`, which bounds elaboration time and changes
   nothing that is checked); `Sol/Cmp16SSCalib.lean`, `Sol/Cmp16MxCalib.lean` and `Sol/Cmp16NxCalib.lean`
   fail by design with item 26's three mutations on each build's bf16 eq kernel.
32. The bf16 and fp16 clamp and addcmul kernels at vector width 8 with contiguous inputs, no fork
   change (`Sol/T16*.lean`, `Sol/TernClampBF16.lean`, `Sol/TernAddcmulBF16.lean`, `Sol/TernClampF16.lean`,
   `Sol/TernAddcmulF16.lean`). A new template for three 16-bit inputs, built from the two-input 16-bit
   template (`AddSym`) with a third input row `C = e + 2 q se` read beside the other two (four 32-bit
   words per full window, one element per tail element). clamp's vector path packs two `selp.b16`
   results per word, which runs only with item 27's pack. Each full window's four output words hold
   `vt` of the matching words of the three rows, and each tail element `ut` of its three elements
   (`ternop16_symbolic`, `ternop16_every_element` in `Sol.T16`); `ut` and `vt` are read off the kernel by
   `gen/gen_b16tern8.py`. The preconditions (`T16Launch` in `Sol/T16Sound.lean`) are `AddLaunch`'s with the
   third input's pointer, row stride and separation from the output added. `Sol/T16Calib.lean` fails by
   design on four wrong builds: bf16 addcmul checked against clamp's values, bf16 clamp with the first
   output word's halves swapped, with the tail's second element stored one element too far, and with its
   third input row read from the second input's pointer.
33. The bf16 and fp16 clamp and addcmul kernels with all three inputs strided (vector width 8), no
   fork change (`Sol/T16S*.lean`, `Sol/HexCongr.lean`, `Sol/S3ClampBF16.lean`, `Sol/S3AddcmulBF16.lean`,
   `Sol/S3ClampF16.lean`, `Sol/S3AddcmulF16.lean`). A template built from the two-input strided 16-bit
   template (`UsBB`) with a third strided input read at `e + 2 q se + 2 k sse`, eight 16-bit reads per
   input per full window and one per input per tail element. `Sol/T16SEval.lean` is generated
   (`gen/gen_t16seval.py`): each term is matched against a term of the strided one-input kernel (`UsB`)
   with the parameters renamed for one of the three inputs, and its value follows by `rfl` from that
   kernel's lemma. Each full window's four output words hold `ht` of the six elements behind them
   (elements `2 j` and `2 j + 1` of each row), and each tail element `ut` of its three elements
   (`ternss_b16_symbolic`, `ternss_b16_every_element` in `Sol.T16S`); `HexCongr` is the six-operand
   congruence `ht` needs. The preconditions (`T16SLaunch` in `Sol/T16SSound.lean`) are `UsBBLaunch`'s
   with the third input's pointer, row stride, element step and separation from the output added.
   `gen/gen_b16ternss.py` reads `ut` and `ht` off each kernel. `Sol/T16SCalib.lean` fails by design on
   item 32's four mutations, made on the strided bf16 clamp kernel.

34. The fp32 clamp, addcmul, addcdiv and lerp kernels in the six builds where some inputs are contiguous
   along the row and the others strided (vector width 4), no fork change (`Sol/F32X*.lean` and the
   instances `Sol/X<Op>F32<MIX>.lean`, where `<MIX>` names each input `C` for contiguous or `S` for
   strided, for example `Sol/XLerpF32CSS.lean`). One template per mix, each generated
   (`gen/gen_f32x_base.py`, `gen/gen_f32x_eval.py`, `gen/gen_f32x_nodes.py`, `gen/gen_f32x_proof.py`).
   A contiguous input is read as two 64-bit words per full window and a strided one as four 32-bit
   reads at `p + 4 q rs + 4 k ss`. `Sol/F32XEval<MIX>.lean` is generated the same way as item 33's
   eval file: each term is matched against a term of the contiguous fp32 kernel (`F32`) or of the
   strided one-input kernel (`F32S`) with the parameters renamed, and its value follows by `rfl` from
   that kernel's lemma. Each full-window element holds `vt` of its three input elements and each tail
   element `bt` of its three (`ternx_f32_symbolic`, `ternx_f32_every_element` in `Sol.F32X<MIX>`); the
   template takes the two value functions separately, which lerp needs (its full windows compute the
   multiply with the operands in the other order in some mixes). The preconditions (`F32XLaunch` in
   `Sol/F32XSound<MIX>.lean`) are the launch parameters (three input pointers, row strides and an
   element step for each strided input), the same 32-bit range bounds as the other fp32 templates, and
   each input's separation from the output. `gen/gen_f32x_inst.py`
   reads `bt` and `vt` off each kernel through `gen/F32XExtract.lean.tmpl`; `gen/dump_ptx.py` takes
   `s` in `EW_STEPS` for a strided input. `Sol/F32XSpecs.lean` checks the values (table above).
   `Sol/F32XCalib.lean` fails by design on four wrong builds of the mix with the first input
   contiguous: addcmul checked against clamp's values, clamp with the first two elements of the
   full-window store swapped, with the tail's second element stored one element too far, and with the
   second input's second strided element read from the third element's address.

35. The fp32 lerp kernel with all three inputs strided, no fork change (`Sol/F32S3LPaths.lean`,
   `Sol/F32S3LSound.lean`, `Sol/F32S3LTheorem.lean`, `Sol/S3LLerpF32.lean`). Its full windows compute
   `fma(y - x, w, x)` and its tail `fma(w, y - x, x)`, so the all-strided template, which takes one value
   function, could not take it. `F32S3L` is a copy of that template (`F32S3`, reusing its nodes and eval
   files) in which full windows store `vt` and the tail `bt` (`ternss_f32_symbolic`,
   `ternss_f32_every_element` in `Sol.F32S3L`), with the same preconditions (`F32S3Launch`).
   `gen/gen_f32ternssl.py` reads `bt` and `vt` off the kernel. `Sol/S3LSpecs.lean` checks the values
   (table above). `Sol/S3LCalib.lean` fails by design on four checks: the full windows checked against
   the tail's value function, the kernel with the first two elements of the full-window store swapped,
   with the tail's second element stored one element too far, and with the second input's second
   full-window element read from the third element's address.

36. The bf16 and fp16 clamp and addcmul kernels (vector width 8) in the six builds where some inputs are
   contiguous along the row and the others strided, no fork change (`Sol/T16X*.lean` and the instances
   `Sol/X<Op><DT><MIX>.lean`, for example `Sol/XClampBF16CSS.lean`). One template per mix, generated as in
   item 34 (`gen/gen_t16x_base.py`, `gen/gen_t16x_nodes.py`, `gen/gen_t16x_eval.py`,
   `gen/gen_t16x_proof.py`), from the bf16 clamp kernel; the fp16 kernels and both dtypes' addcmul take the
   same templates. A contiguous input is read as four 32-bit cells per full window and a strided one as
   eight 16-bit elements at `p + 2 q rs + 2 k ss`. `Sol/T16XEval<MIX>.lean` matches each term against the
   contiguous 16-bit two-input kernel (`AddSym`) or the strided 16-bit one-input kernel (`UsB`). Each of a
   full window's four output cells holds `ht` of six operands: each strided input's two elements behind it,
   and each contiguous input's 32-bit cell in both of its places, of which `ht` takes the low half in the
   first and the high half in the second, so the six-operand congruence of item 33 (`HexCongr`) applies
   unchanged. Each tail element holds `ut` of its three elements (`ternx_b16_symbolic`,
   `ternx_b16_every_element` in `Sol.T16X<MIX>`). The preconditions (`T16XLaunch` in
   `Sol/T16XSound<MIX>.lean`) are the launch parameters, the same 32-bit range bounds as the other 16-bit
   templates, and each input's separation from the output. `gen/gen_t16x_inst.py` reads `ut` and `ht` off
   each kernel through `gen/T16XExtract.lean.tmpl`. `Sol/T16XSpecs.lean` checks the values (table above).
   `Sol/T16XCalib.lean` fails by design on four wrong builds of the bf16 mix with the first input
   contiguous: addcmul checked against clamp's values, clamp with the first two 32-bit cells of the
   full-window store swapped, with the tail's second element stored one element too far, and with the second
   input's second full-window element read from the third element's address.

37. Mixed-precision add and sub, by rewriting in the frontend (`Frontend/Kernel.lean`,
   `KSt.expandMixAddSub`), changing nothing in the semantics or the executor. The bf16 and fp16 addcdiv
   kernels use `add.rn.f32.{bf16,f16} d, a, c` (`d = (float) a + c`) and the lerp kernels
   `sub.rn.f32.{bf16,f16} d, a, c` (`d = (float) a - c`), which the parser rejected. The frontend now
   reads `add` as `fma.rn.f32.s d, a, 1.0, c` and `sub` as `neg.f32 d, c` followed by
   `fma.rn.f32.s d, a, 1.0, d`, in the same place it already rewrites `cvt.rn.relu` (`expandCvtRelu`).
   Both are exact in IEEE arithmetic, signed zero included: multiplying `a` by `1.0` is exact, so the
   mixed-precision fma, which the semantics already has, rounds `a + c` (or `a + (-c)`, which is IEEE's
   `a - c`) once to nearest even, and negation is exact. `a` is a 16-bit register and `d` a 32-bit one,
   so they never alias, and `neg` reads `c` before writing `d`. (Until item 40 the `sub` was
   `fma.rn.f32.s d, a, -1.0, c` then `neg.f32 d, d`, which gives `-0` where `a = c` and IEEE gives `+0`;
   the model has one zero, so no theorem changed, but the rewrite was not exact as claimed.) Only the plain `.rn` forms are rewritten. With it, bf16 and fp16
   addcdiv and lerp fit the existing templates unchanged in every build they cover: vector width 8
   contiguous (`TernAddcdivBF16` and the like, item 32's template), vector width 1 (`W1Addcdiv`,
   `W1Lerp` and their `F16` versions), all three inputs strided (`S3AddcdivBF16` and the like, item 33)
   and the six mixed builds (`XAddcdivBF16CCS` and the like, item 36), 36 kernels from the existing
   generators. `Sol/T16XSpecsB.lean` checks the mixed-stride kernels against the all-strided ones (table
   above). `Sol/MixAddCalib.lean` fails by design on three checks: the bf16 addcdiv kernel with its
   first full-window `add.rn.f32.bf16` made a `sub`, the bf16 lerp kernel with its first full-window
   `sub.rn.f32.bf16` made an `add`, and the lerp kernel checked against addcdiv's value functions.

38. `where` in fp32, bf16 and fp16 (3 kernels), by one frontend rewrite and two executor steps. The
   kernel's first input is a bool tensor (one byte per element). With the release and the fork before this
   item, the executor stopped in both paths (`Sol/WhereScreen.lean`): the full window at a byte permute of
   the loaded condition word, and the tail at a load whose address a `selp` on the loaded condition byte
   chooses. The changes:
   - Frontend (`Frontend/Kernel.lean`, `KSt.expandSelpLoad`): a `selp.b64 a, y, x, p` followed at once by
     `ld.global r, [a+k]` becomes the same `selp`, then a branch on `p` to a load from `[y+k]` or from
     `[x+k]`. It is exact: the `selp` is kept, so `a` holds what it held, and each branch reads the
     address the `selp` would have chosen. The executor handles a branch on a data predicate by merging
     the two sides, which it cannot do for a load whose address is data.
   - Executor (`Reconstruct/StmtCert.lean`, `Reconstruct/PureCert.lean`): `prmt` with immediate second
     operand and selector now takes a first operand of any kind (a loaded word), giving the term
     `prmt(a, b, c)`; before, it took integers only (item 25). `cvt.u16.u32` now takes any operand,
     giving a 16-bit truncation term. Both steps are proved in `PtxSem/Symbolic/MetaTheory/StepSoundVal.lean`
     (`step_prmt_imm_val`, `step_cvt_u16u32_val`; the truncation from the 16-bit component of
     `ReadsValBits32`), and both executors take them.
   Statements: `Sol/F32WTheorem.lean` (`where_f32_symbolic`, `where_f32_every_element`) and
   `Sol/T16WTheorem.lean` (`where16_symbolic`, `where_bf16_every_element`, `where_f16_every_element`).
   With `R` rows of `n` elements, element `k` of row `q` ends holding the element of the first input `x`
   where its condition byte is not 0, else the element of `y`, at the same row and element. In a full
   window the condition byte is byte `k mod 4` (fp32) of the 32-bit word at `c + q sc + 4 (k / 4)`, read
   by the kernel's `prmt` and truncation and compared with 0; in bf16 and fp16 each 32-bit output cell
   `o + 2 q so + 4 (k / 2)` packs two elements, chosen by bytes `2 ((k / 2) mod 2)` and
   `2 ((k / 2) mod 2) + 1` of that word. In the tail the condition byte at `c + q sc + k` is widened and
   compared with 0. The tail's choice is a branch on that byte, which the executor merges and records as
   a guard, so the grid theorem needs each such guard to have a truth value: the theorems assume every
   condition byte the kernel reads is an integer (`hcond`), as a bool tensor's bytes are. The launch
   preconditions (`F32WLaunch`, `T16WLaunch` in the `Sound` files) are the three-input ones with the
   condition's row stride `sc` in bytes, a multiple of 4 (fp32) or 8 (bf16, fp16). The value is the
   select read off the kernel, counted as indexing and memory only. `Sol/F32WCalib.lean` and
   `Sol/T16WCalib.lean` fail by design on four checks each: a full window taking one element's condition
   from the neighboring byte, a full window choosing the inputs the other way round for one element, a
   tail element reading the next condition byte, and a tail element choosing the inputs the other way
   round (in bf16 for the 16-bit proof; the fp16 kernel's PTX is the same but for its name).
   `gen/dump_ptx.py` now passes an op's bool inputs as `torch.bool`.
39. Three core changes from the tensor-core work (draft PR 39), reviewed and applied here so that the
   fork's core keeps one owner. They serve that work's proofs of `cp.async`, shared buffers reused across
   pipeline stages, and vector shared loads; no module in `sol/` changes.
   - Async reads (`GridSoundVal.lean`, `GridBridge.lean`): when a `cp.async` copy completes,
     `CTAAuxSound.async_sound` may assume that global memory still holds the launch's data on every read
     footprint of the CTA's threads, as a thread step already may. Both call sites supply it from the
     grid memory invariant (`GridMemInv.readsEq`).
   - CTA invariant over shared state (`GridSoundVal.lean`, `WarpBfly2.lean`, `WarpShared.lean`):
     `ctaInv` takes the CTA-local state as well as the threads, so it can say what a shared buffer holds
     at the threads' current positions. New obligations `cluster_cta` and `clc_cta` cover the steps that
     change shared state without a thread step, and `async_cta` gets the completed copy's facts. All of
     them default to `trivial` when `ctaInv` is `True`, and the two existing instances (`ofBflyShfl`,
     `ofShared`) prove them.
   - Vector shared loads (`GridSoundVal.lean`, `FootprintCert.lean`, `StepVal.lean`, `WarpBfly2.lean`,
     `WarpShared.lean`): `ShLoadAt` adds a statement for `ld.shared.v*` into 32-bit registers (element
     `j` as the incoming warp value `2 + j`), `ofNoWarpAsync` takes a matching obligation that no vector
     shared load occurs, and `instrIsNoCollAsync` now counts `ld.shared.v*` as a shared access, so the
     collective-free route no longer accepts it.

40. Fixes from the definitions audit (23 December). The mixed-precision `sub` rewrite of item 37 is now
   `neg.f32 d, c; fma.rn.f32.s d, a, 1.0, d`, exact in IEEE arithmetic with signed zero (the old form gave
   `-0` for equal operands); the 18 bf16 and fp16 lerp instances store the new term,
   `ffmaMix(a, 1.0, neg c)` in place of `neg(ffmaMix(a, -1.0, c))`, and their proofs were rebuilt.
   `Sol/DefCheck.lean` checks the float definitions the proofs rest on against exact IEEE results, for
   every ordered field: fp32 codes for 1, 2, 3, 6, 1/2, -1, 0 and the smallest subnormal decode to those
   values, `+inf`, `-inf` and a NaN code decode to `⊤`, `⊥` and no value; `add`, `sub`, `mul`, `div`,
   `fma`, `min`, `max` and `neg` give `1 + 2 = 3`, `1 - 3 = -2`, `2 · 3 = 6`, `3 / 2`, `2 · 3 + 1 = 7` and
   the like, through `FP.bin` as the instructions reach them; and the cases with no value (`inf - inf`,
   `0 · inf`, `1 / 0`) have none. `Sol/DefCalib.lean` copies six definitions with one mistake each
   (`add` as a difference, `sub` with swapped operands, `mul` as a sum, `div` with swapped operands,
   `fma` adding first, the fp32 decoder's exponent bias off by one) and proves, in `ℚ`, that each copy
   violates its check, so a semantics carrying any of these mistakes would not build `DefCheck`. The
   checks cover fp32 decoding and the exact arithmetic, not the 16-bit decoders, the conversions or the
   transcendental functions.

Re-check (after item 3): every module of `sol/` was rebuilt against the fork as it then stood. Every
proof that passes with only the divsafe patch passed with the fork (450 modules; the 7 whose imports
the fork does not touch pass on their own). `Sol.SsDiv` and `Sol.SsDivF16` ran out of memory inside
the parallel build and pass when built alone. The modules that already failed (calibration, screens
and probes) fail the same way.

Re-check (after items 4 and 5): every module of `sol/` was rebuilt against the fork as it now stands
(the shared-memory steps, the barrier as a tracked collective, the pure-step rule's new exclusions).
Every proof that passed before passes, and the modules that failed before (calibration, screens and
probes) fail the same way. `Sol.SsDiv`, `Sol.SsAddF16` and `Sol.SsSub` ran out of memory inside the
parallel build and pass when built alone. The new modules build, except `Sol.RowSum2Calib`, which
fails by design.

Re-check (after item 16): every module of `sol/` was rebuilt against the fork with the predicate
step. Every proof passes, and every calibration module fails by design, each on its own `decide`
returning false. Built four at a time, the reduction checks run out of memory (Lean exit 137); each
was rebuilt alone and passes. `Sol.MXTheorem` and the other `MX*` files are the unfinished
max-with-index instance and are not in this PR.

Re-check (after items 17 to 19): every module of `sol/` was rebuilt again against the fork with the
byte store, the same way (a parallel pass, then each reduction's checks, final and tree modules and
each calibration module built alone). Every proof passes, every calibration module fails on its own
`decide`, and the only other failures are the screens and probes that failed before.

Re-check (after items 20 to 23): every module of `sol/` was rebuilt against the fork with the
integer comparison and the sign-extending conversion, the same way (a parallel pass, then each
reduction's checks, final and tree modules and each calibration module built alone). Every proof
passes, the max-with-index modules included; every calibration module, `Sol.MXCalib` included, fails
on its own `decide`; the parallel pass's other failures are the screens and probes that failed before
and modules the machine ran out of memory on (Lean exit 137), each of which passes alone.

Item 24 changes nothing in the fork or in existing modules, so the earlier re-check stands. Its new
modules (`MN*`, `AG*` and `AI*`) were built one at a time against the fork: every proof passes with
only `propext`, `Classical.choice` and `Quot.sound`, and the three calibration modules each fail on
their own `decide`.

Re-check (after items 25 and 26): item 25 changes the fork (the `prmt` step), so every module of
`sol/` was rebuilt against it the same way as before: the fork itself (all 4025 jobs), a parallel
pass over `sol/`, then each reduction's theorem, checks, final and tree modules, the shared-memory
and comparison instances and each calibration module built alone, then a final parallel pass. Every
proof passes; the 18 comparison kernels pass; all 20 reduction and comparison calibration modules fail
on their own `decide`, as do the elementwise ones; the only other failures are the 8 screens and probes
that failed before. The parallel passes ran out of memory (Lean exit 137) on 11 reduction theorems
and 3 calibration modules, each of which gives the result above when built alone.

Re-check (after item 27): item 27 changes both executors' 32-bit pack, so every module of `sol/` was
rebuilt against the fork again the same way: the fork itself (all 4025 jobs), a parallel pass, then
each reduction's theorem, checks, final and tree modules, the shared-memory and comparison instances,
and every module the parallel pass failed, built alone, then a final parallel pass. Every proof passes,
the existing 16-bit ones included (their kernels' unaligned-load branch still stops the executor, so
they take the same terms); the 32 new instances pass; every calibration module, `Sol.Sel16Calib`
included, fails on its own `decide`; the only other failures are the 8 screens and probes that failed
before.

Items 28 to 36 change nothing in the fork or in existing modules, so the re-check after item 27
stands. Their new modules were built one at a time against the fork: every proof passes with only
`propext`, `Classical.choice` and `Quot.sound`, and the fifteen calibration modules each fail on their own
`decide`.

Re-check (after item 37): item 37 changes the fork's frontend (mixed-precision `add` and `sub` become
`fma`), so every module of `sol/` was rebuilt against the fork again the same way: the fork itself
(all 4025 jobs), a parallel pass, then each reduction's theorem, checks, final and tree modules and
every module the parallel pass failed, built alone, then a final parallel pass, then the calibration
modules that pass ran out of memory on, built alone. Every proof passes; the 36 new instances pass;
every calibration module, `Sol.MixAddCalib` included, fails on its own `decide`; the only other
failures are 5 screens and probes that failed before. The parallel passes ran out of memory only on
modules that pass, or fail by design, when built alone.

Re-check (after item 38): item 38 changes the fork's frontend and both executors, so every module of
`sol/` was rebuilt against the fork again the same way: the fork itself (all 4025 jobs), a parallel
pass, then each reduction's theorem, checks, final and tree modules (130 modules, all pass) and every
module the parallel pass failed, built alone, then a final parallel pass. Every proof passes; the 3 new
`where` kernels pass; the 53 calibration modules built alone, `Sol.F32WCalib` and `Sol.T16WCalib` included,
fail only on their own `decide`, and the other 11 (reduction calibrations the parallel pass skipped) fail
in the final parallel pass; the only other failures are the 5 screens and probes that failed before
(`Sol.AddSym`, `Sol.F32Screen`, `Sol.MaxSite`, `Sol.MaxSymX`, `Sol.UnSymX`).

Re-check (after item 39): item 39 changes the fork's grid soundness theorem and its CTA proof
interface, so every module of `sol/` was rebuilt against the fork again the same way: the fork itself
(all 4025 jobs), a parallel pass, then each reduction's theorem, checks, final and tree modules (130
modules, all pass, the shared-memory and butterfly ones included) and every module the parallel pass
failed or skipped, built alone, then a final parallel pass. No module in `sol/` needed a change. Every
proof passes; all 64 calibration modules fail, each built alone and only on its own `decide`; the only
other failures are the same 5 screens and probes.

Re-check (after item 40): item 40 changes the frontend's mixed-precision `sub` rewrite, which changes
the instruction terms of every kernel that uses it, so every module of `sol/` was rebuilt against the
fork the same way: the fork itself (all 4025 jobs), a parallel pass, the 130 reduction modules built
alone (all pass), every module the parallel pass failed or skipped built alone, then a final parallel
pass. The 18 lerp modules needed their value terms rewritten to the new form (item 40); no other
module changed. Every proof passes, `Sol.DefCheck` and `Sol.DefCalib` build, all 64 calibration modules
fail, each built alone and only on its own `decide`, and the only other failures are the same 5
screens and probes.

## How it works

TensorLean's release ships the PTX semantics, a PTX structurer (`stmt_of%`), a certified symbolic
executor (`PureCert.pureExecStmt` and its soundness theorem) and a grid soundness theorem. It does not
ship the proof generator the paper describes. The proof uses the shipped parts and adds:

1. `Sol/PathExec.lean`, `Sol/PathGrid.lean`: an executor that follows one branch per thread when the
   branches store (the released one gives up), with its soundness proof, and the grid assembly.
2. Division by the window count `W`. The kernel computes `row = t / W`. The released executor never
   accepts `div`, because division by zero is undefined. `tensorlean-divsafe.patch` lets it accept a
   divisor of the form `max(x & (2^(w-1)-1), c)` with `1 ≤ c`, which is never zero or negative, and
   extends the soundness proofs to match (Lean re-checks them). `Sol/NzDiv.lean` rewrites the
   parameter `W` to that form, sound because `W ≥ 1`. The semantics are untouched.
3. Each thread takes one of three paths: exit, full vector window, or a tail of `m < 8` guarded
   stores. `Sol/AddSymNodes.lean` records the 10 runs' writes and reads with the stored values left
   as the op's functions of the input cells; `PathsOk` in `Sol/AddSymPaths.lean` states that a kernel's runs match them.
4. `Sol/AddSymEval.lean`, `Sol/AddSymSound.lean`: the symbolic addresses evaluate to the intended
   row and window offsets for any shape; reads stay in the input rows; no two threads write
   overlapping cells; store bases don't wrap.
5. `Sol/AddSymTheorem.lean`: the grid obligations and the generic theorems, for any kernel body and
   operation that satisfy `PathsOk`.
6. `gen/gen_binop.py` runs the executor on an op's PTX, reads off its value functions `ut` (two
   elements) and `vt` (two 32-bit pairs), and emits one instance file (`Sol/EwAdd.lean` and so on):
   the kernel body, `ut`, `vt`, and `PathsOk` proved by `decide`. Nothing in the generator is trusted:
   a wrong PTX or operation fails the build.

7. One-input kernels: `Sol/UnSymNodes.lean`, `UnSymPaths.lean`, `UnSymSound.lean`, `UnSymTheorem.lean`
   follow the same plan. Their address terms are the add kernel's at other parameter offsets;
   `UnSymEval.lean` pairs each with the add term for the same quantity, checked by `rfl`, so the add
   kernel's address lemmas carry over. `gen/gen_unop.py` runs the executor on an op's PTX, reads off
   `ut` and `vt`, and emits `Sol/Un<Op>.lean`.

8. fp32 kernels: `Sol/F32Nodes.lean`, `F32Paths.lean`, `F32Eval.lean`, `F32Sound.lean`, `F32Theorem.lean`
   (two inputs) and `Sol/F32U*.lean` (one input) follow the same plan for 4-element windows, 64-bit
   vector loads and 32-bit stores, with one value function `ut` for both paths. `F32Eval.lean` proves
   the fp32 address arithmetic (element size 4, alignment masks −4 and −16, offset test against 12);
   `F32UEval.lean` pairs the one-input terms with the two-input ones by `rfl`. `gen/gen_f32bin.py` and
   `gen/gen_f32un.py` emit the instances.

9. Three-input fp32 kernels: `Sol/F32T*.lean`. A three-input shape gives two two-input shapes, inputs
   `(a, b)` and `(a, c)`, and `F32TEval.lean` pairs each three-input address term with the two-input
   term under one of them, by `rfl`. `gen/gen_f32tern.py` emits the instances.

10. Broadcast fp32 kernels: `Sol/F32B*.lean`. The first input's and the output's terms are the
   two-input kernel's; under `dupA s`, the shape with `a` in `b`'s place, they evaluate like the
   two-input terms (`rfl`), so those lemmas apply with `a`'s preconditions alone. The broadcast address
   has its own lemma. Vector lanes get one value function each, since the compiler orders commutative
   operands differently per lane. `gen/gen_f32bcast.py` emits the instances.

11. First-input broadcast fp32 kernels: `Sol/F32A*.lean`. The kernel is the second-input broadcast
   kernel with the input pointers and strides read from exchanged parameter offsets. `F32AEval.lean`
   defines `envA s`, the environment with `s.a` at offset 8 and `s.b` at offset 0, and proves by
   `rfl` that each of this kernel's address terms evaluates under `envA s` as the matching `F32B` term
   does under the usual environment, so every `F32B` address lemma carries over. The per-thread and
   whole-grid proofs are `F32B`'s with that environment and this kernel's read order.
   `gen/gen_f32bcasta.py` emits the instances.

12. bf16 and fp16 broadcast kernels: `Sol/B16B*.lean` and `Sol/B16A*.lean`, built from the 16-bit
   two-input proof (`AddSym*`) the way items 10 and 11 are built from the fp32 one: `B16BEval.lean`
   pairs each first-input and output term with the `AddSym` term under `dupA` (`rfl`), with its own
   lemma for the broadcast address, and `B16AEval.lean` pairs each first-input-broadcast term with the
   `B16B` term under `envA` (`rfl`). `gen/gen_b16bcast.py` and `gen/gen_b16bcasta.py` emit the
   instances.

13. Vector-width-1 kernels: `Sol/V1*.lean` (fp32), `Sol/V1H*.lean` (16-bit) and `Sol/V1U*.lean` (one fp32
   input; its terms are `rfl` to the two-input `V1` terms, from which its address lemmas carry over) and
   `Sol/V1HU*.lean` (one 16-bit input, `rfl` to `V1H` the same way), and `Sol/V1T*.lean` and `Sol/V1HT*.lean`
   (three inputs: a shape gives two two-input views, inputs `a, b` and `a, c`, and every term is `rfl`
   to a `V1` or `V1H` term under one of them, as in the width-4 three-input proof). Three paths (no row,
   element in the row, element past the row's end). The row and window terms are the contiguous
   kernels' (`rfl` to `F32` or `AddSym` terms); each address is `base + size (q stride + r)`, from a
   sign-extended row offset plus the zero-extended window index, with its own lemma (`V1Eval.addr`).
   `gen/gen_v1f32bin.py`, `gen/gen_v1b16bin.py`, `gen/gen_v1f32un.py`, `gen/gen_v1b16un.py`, `gen/gen_v1f32tern.py` and
   `gen/gen_v1b16tern.py` emit the instances.

14. One fp32 input with any row stride: `Sol/F32S*.lean`. The window, guard and output terms are the
   contiguous one-input kernel's (`rfl` to `F32U` terms, with the output in every pointer field of the
   shape so that only the output's alignment is assumed). Each read is new: `F32SEval.strAddr` gives
   `base + 4 (k ss)` for the 64-bit multiply by the sign-extended step, and the vector path's later
   reads step by `4 ss` (`stepNext`). `gen/gen_f32uns.py` emits the instances.

15. One bf16 or fp16 input with any row stride: `Sol/UsB*.lean`, the same construction over the
   contiguous 16-bit one-input kernel's terms (`UsBEval`, `rfl` to `UnSym` terms), with 8 strided reads
   per window and 8 tail elements. The full-window value is a two-argument function `pt` on the input
   cells (`AddSym.BCongr`), so ops that round a pair with one instruction fit the same proof.
   `gen/gen_b16uns.py` emits the instances.

16. Two fp32 inputs, both strided: `Sol/F32SS*.lean`. Every term is a term of the strided one-input
   kernel with the parameters at other offsets, so `F32SSEval` is `rfl` transfers: the first input's
   reads evaluate like that kernel's under `(a, sa, ssa)`, the second input's under `(b, sb, ssb)`.
   A read lies in either input's row (`InRows`), each kept apart from the output. `gen/gen_f32binss.py`
   emits the instances.

17. Two bf16 or fp16 inputs, both strided: `Sol/UsBB*.lean`, the same transfers from the strided 16-bit
   one-input kernel. A full-window store is a four-operand function `qt` of the input cells
   (`QCongr`, `QuadCongr.lean`). `gen/gen_b16binss.py` emits the instances.

18. Three fp32 inputs, all strided: `Sol/F32S3*.lean`, the same transfers with a third valuation
   `(d, sd, ssd)`; a read lies in one of three input rows. `gen/gen_f32ternss.py` emits the instances.

19. Two fp32 inputs, the first contiguous and the second strided: `Sol/F32M*.lean`. The first input's
   terms are the contiguous two-input kernel's terms (`F32`) and the second input's are the strided
   one-input kernel's (`F32S`) under `(b, sb, ssb)`, so `F32MEval` is again `rfl` transfers. A read lies
   in the first input's window or the second input's row. `gen/gen_f32binm.py` emits the instances.

20. Two fp32 inputs, the first strided and the second contiguous: `Sol/F32N*.lean`. The kernel is
   item 19's with parameters 0 and 8, and 40 and 44, exchanged. `F32NNodes` is `F32MNodes` with those
   parameters exchanged (the reads listed in this kernel's order), each `F32NEval` lemma is the `F32M`
   one under the exchanged valuation `envIN` (definitional equality), and `F32NSound` and `F32NTheorem`
   are item 19's proofs over these. `gen/gen_f32binn.py` emits the instances.

21. Two bf16 or fp16 inputs, the first contiguous and the second strided: `Sol/B16M*.lean`. The first
   input's and the output's terms are the contiguous 16-bit two-input kernel's (`AddSym`) and the second
   input's are the strided 16-bit one-input kernel's (`UsB`) under `(b, sb, ssb)`, so `B16MEval` is `rfl`
   transfers. A full-window store is a three-operand function `vt` of the first input's 32-bit cell and
   the second input's two elements (`B16M.TCongr`, proved by the `tcongr` tactic). `gen/gen_b16binm.py`
   emits the instances.

22. Two bf16 or fp16 inputs, the first strided and the second contiguous: `Sol/B16N*.lean`, built from
   item 21 the way item 20 is built from item 19 (parameters exchanged, terms renumbered to match,
   lemmas carried by definitional equality). `gen/gen_b16binn.py` emits the instances.

23. Two fp32 inputs with two outer dimensions: `Sol/F32O*.lean`. The kernel computes each row start
   with `div.s32` and `rem` by the raw first outer size (parameter 36) as well as by the window count, so
   the executor runs with `nzRewrite2 28 36` (`Sol/NzDiv2.lean`, proved sound like the one-parameter
   rewrite). Each thread is given a virtual one-outer-dimension shape whose input row starts are its own
   (`shapeO`: input pointers `a + 4 off S0 sa0 sa1 q`, input strides 0). `F32OEval` proves the three
   row-start terms by hand and maps every other node to the contiguous kernel's node (`F32Eval`) by
   congruence, so `F32OSound` and `F32OTheorem` are the contiguous proofs over per-thread shapes, with the
   read and write separation taken from `off`'s bounds. `gen/gen_f32o.py` emits the instances.

24. One fp32 input with two outer dimensions: `Sol/F32Q*.lean`. Every address and guard term of this
   kernel, valued at its own parameter offsets (`envIQ`), evaluates exactly like the matching term of
   item 23's kernel (`rfl`), so `F32QEval` carries item 23's lemmas, row starts included. Shapes copy the
   input's row start into the second input's fields so that item 23's per-thread preconditions hold, and
   `F32QSound` and `F32QTheorem` are the one-input proofs (`F32USound`, `F32UTheorem`) over these shapes.
   `gen/gen_f32uno2.py` emits the instances.

`Sol/AddTheorem.lean` is an earlier proof of add for one fixed launch (2 rows of 16, one CTA), kept
because it is independent of the patch.

## Calibration

`Sol/AddSymCalib.lean` runs the vector-path check of `PathsOk` on three wrong inputs, and `decide`
proves it false on each, so no theorem can be built for them: a build where one vector lane adds the
wrong input element, a build whose window offset shifts by 2 instead of 3 (it also fails all 8 tail
checks), and the sub kernel paired with add's operation. `Sol/UnSymCalib.lean` does the same for the
one-input proof: neg with one lane negating the wrong element, neg with the window offset shifted,
and neg paired with abs's value functions all fail. `Sol/F32Calib.lean` and `Sol/F32UCalib.lean` do
the same for fp32: add (or neg) with two vector lanes swapped in the store, with the window offset
shifted by 1 instead of 2, and with one tail element computed wrongly, and maximum paired with
minimum's value function (abs with neg's for one input), all fail. `Sol/F32TCalib.lean` does the same
for the three-input proof on addcmul (lanes swapped, window offset shifted, a tail element squaring
one input) and on addcdiv paired with addcmul's value function. `Sol/F32BCalib.lean` does it for the
broadcast proof: add with two lanes swapped in the store, add whose first tail element reads the next
broadcast element, and broadcast sub paired with add's value functions; `Sol/F32ACalib.lean` makes the
same three mutations of the first-input broadcast kernels, and `Sol/B16BCalib.lean` and
`Sol/B16ACalib.lean` make them on the bf16 broadcast kernels (two output cells swapped in the store, the
first tail element reading the next broadcast element, sub paired with add's value functions).
`Sol/W1Calib.lean` does it for the vector-width-1 proofs on fp32 and bf16 add (the store moved one
element on, the first input read one element on, sub paired with add's value function), and
`Sol/W1UCalib.lean` and `Sol/W1HUCalib.lean` for the one-input fp32 and bf16 proofs on neg (store moved,
read moved, abs paired with neg's value function), `Sol/UsCalib.lean` for the strided one-input proof on neg (a vector lane reading one element past its
strided address, a tail element stored one element too far, abs paired with neg's value function),
`Sol/SsCalib.lean` for the two-strided-input proof on add (the second input's second vector lane one
element past its strided address, the second tail element stored one element too far, sub paired with
add's value function), `Sol/SsBCalib.lean` for the 16-bit version on bf16 add (the same three
mutations), `Sol/S3Calib.lean` for the all-strided three-input proof on addcmul (the second input's
second lane one element past its address, the second tail element stored one element too far, addcdiv
paired with addcmul's value function), `Sol/MxCalib.lean` for the contiguous-and-strided proof on add
(the second input's second vector lane one element past its strided address, the second tail element
stored one element too far, sub paired with add's value functions), `Sol/NxCalib.lean` for the
strided-and-contiguous proof on add (the same three mutations, on the strided first input),
`Sol/MxBCalib.lean` and `Sol/NxBCalib.lean` for the two 16-bit contiguous-and-strided proofs on bf16
add (the same three mutations), `Sol/O2Calib.lean` for the two-outer-dimension proof on add (the first
input's row start using its second outer stride in place of its first, the second tail element stored one
element too far, sub paired with add's value function), `Sol/Q2Calib.lean` for the one-input
two-outer-dimension proof on neg (the same two mutations, and abs paired with neg's value function),
`Sol/UsBCalib.lean` for the strided 16-bit proof on bf16 neg (the second input read of a full window
one element past its strided address, the second tail element stored one element too far, abs paired
with neg's value functions), and
`Sol/W1TCalib.lean` for the three-input proofs
on fp32 and bf16 clamp (store moved, third input read moved) and a wrong op pairing in each, and
`Sol/T16Calib.lean` and `Sol/T16SCalib.lean` for the 16-bit three-input proofs at vector width 8,
contiguous and all strided (items 32 and 33), `Sol/F32XCalib.lean` for the fp32 three-input proofs
with mixed strides (item 34), `Sol/S3LCalib.lean` for the all-strided fp32 lerp proof (item 35), and `Sol/T16XCalib.lean` for the 16-bit
three-input proofs with mixed strides (item 36), and `Sol/MixAddCalib.lean` for the fork's mixed-precision
add and sub (item 37), and `Sol/F32WCalib.lean` and `Sol/T16WCalib.lean` for the `where` proofs (item 38). The
fixed-launch proof has the
same build calibration (`Sol/AddCalib.lean`).

## Rebuild

1. Clone TensorLean at 6d255d5 and apply `tensorlean-divsafe.patch`, then `tensorlean-fork.patch`, to `lean/`.
2. Install Lean 4.34.1 and build `lean/` (Mathlib builds from source if its cache is unreachable).
3. Copy `sol/` beside `lean/` and run `lake build Sol.EwAdd Sol.EwSub Sol.EwMul Sol.EwDiv Sol.UnNeg ...`
   (one module per proved op and dtype), `Sol.UnSpecs`, `Sol.EwSpecs`, `Sol.SpecsF16`, `Sol.F32Specs` and
   `Sol.AddTheorem`, `Sol.RowSumTree` and `Sol.RowSum2Tree` for the two row sums, `Sol.N2Tree`, `Sol.N1Tree`, `Sol.MeanTree`, `Sol.AMaxTree`, `Sol.AMinTree`, `Sol.NInfTree`, `Sol.VarTree`, `Sol.StdTree`, `Sol.VMTree`, `Sol.SMTree`, `Sol.ANTree`, `Sol.ALTree`, `Sol.MXTree`, `Sol.MNTree`, `Sol.AGTree` and `Sol.AITree`, `Sol.CmpOps`, `Sol.Cmp16Ops`, `Sol.CmpBOps`, `Sol.CmpAOps`, `Sol.Cmp16BOps`, `Sol.Cmp16AOps`, `Sol.CmpSSOps`, `Sol.CmpMxOps`, `Sol.CmpNxOps`, `Sol.Cmp16SSOps`, `Sol.Cmp16MxOps` and `Sol.Cmp16NxOps` for the comparisons, `Sol.TernClampBF16`, `Sol.TernAddcmulBF16`, `Sol.TernClampF16` and `Sol.TernAddcmulF16` for the 16-bit three-input ops at vector width 8, `Sol.S3ClampBF16`, `Sol.S3AddcmulBF16`, `Sol.S3ClampF16` and `Sol.S3AddcmulF16` for the same ops with all three inputs strided, `Sol.XClampF32CCS` and the other 23 `Sol.X<Op>F32<MIX>` modules for the fp32 three-input ops with mixed strides, `Sol.S3LLerpF32` for fp32 lerp with all three inputs strided, `Sol.XClampBF16CCS` and the other 23 `Sol.X<Op><DT><MIX>` modules for the 16-bit three-input ops with mixed strides, the bf16 and fp16 addcdiv and lerp modules of item 37, `Sol.F32WTheorem` and `Sol.T16WTheorem` for `where`, the 16-bit select instances (`Sol.EwMaximum`, `Sol.BcMaximum`, `Sol.BaMaximum`, `Sol.SsMaximum`, `Sol.MxMaximum`, `Sol.NxMaximum`, the same for `Minimum`, `Sol.UnRelu`, `Sol.UsRelu`, `Sol.UnLeakyRelu`, `Sol.UsLeakyRelu`, and each with `F16`), for the L2 norm, L1 norm, mean, maximum, minimum, infinity norm, variance, standard deviation, variance and standard deviation with mean, `any`, `all`, the maximum and minimum with their index, `argmax` and `argmin` (build each reduction's `Check0`, `Check1`, `Check2`, `CheckS`, `Final`, `TreeChk` and `Tree` modules one at a time: `lake build` runs four at once, and on a 15 GB machine the reduction checks then run out of memory; `Sol.AMaxCheck0` needs about 7.5 GB alone, and each `Sol.MXCheck*`, `Sol.MNCheck*`, `Sol.AGCheck*` and `Sol.AICheck*` about 13.5 GB).
   `Sol.AddSymCalib`, `Sol.UnSymCalib`, `Sol.F32Calib`, `Sol.F32UCalib`, `Sol.F32TCalib`, `Sol.F32BCalib`,
   `Sol.F32ACalib`, `Sol.B16BCalib`, `Sol.B16ACalib`, `Sol.W1Calib`, `Sol.W1UCalib`, `Sol.W1HUCalib`, `Sol.W1TCalib`, `Sol.UsCalib`, `Sol.UsBCalib`, `Sol.SsCalib`, `Sol.SsBCalib`, `Sol.S3Calib`, `Sol.MxCalib`, `Sol.NxCalib`, `Sol.MxBCalib`, `Sol.NxBCalib`, `Sol.O2Calib`, `Sol.Q2Calib`, `Sol.AddCalib`, `Sol.RowSumCalib`, `Sol.RowSum2Calib`, `Sol.N2Calib`, `Sol.N1Calib`, `Sol.MeanCalib`, `Sol.AMaxCalib`, `Sol.AMinCalib`, `Sol.NInfCalib`, `Sol.VarCalib`, `Sol.StdCalib`, `Sol.VMCalib`, `Sol.SMCalib`, `Sol.ANCalib`, `Sol.ALCalib`, `Sol.MXCalib`, `Sol.MNCalib`, `Sol.AGCalib`, `Sol.AICalib`, `Sol.CmpCalib`, `Sol.Cmp16Calib`, `Sol.CmpBCalib`, `Sol.CmpACalib`, `Sol.Cmp16BCalib`, `Sol.Cmp16ACalib`, `Sol.CmpSSCalib`, `Sol.CmpMxCalib`, `Sol.CmpNxCalib`, `Sol.Cmp16SSCalib`, `Sol.Cmp16MxCalib`, `Sol.Cmp16NxCalib`, `Sol.Sel16Calib`, `Sol.T16Calib`, `Sol.T16SCalib`, `Sol.F32XCalib`, `Sol.S3LCalib`, `Sol.T16XCalib`, `Sol.MixAddCalib`, `Sol.F32WCalib` and `Sol.T16WCalib` fail by design. `Sol.DefCheck` and `Sol.DefCalib` build (item 40).
   `Sol.UsSpecs`, `Sol.UsBSpecs`, `Sol.SsSpecs`, `Sol.SsBSpecs`, `Sol.S3Specs`, `Sol.F32XSpecs`, `Sol.S3LSpecs`, `Sol.T16XSpecs`, `Sol.T16XSpecsB`, `Sol.MxSpecs`, `Sol.NxSpecs`, `Sol.MxBSpecs` and `Sol.NxBSpecs` check the strided kernels' values, and `Sol.O2Specs` and `Sol.Q2Specs` the two-outer-dimension kernels' values. `Sol.W1Specs`, `Sol.W1USpecs` and `Sol.W1TSpecs` check the vector-width-1 values. `Sol.F32BSpecs`,
   `Sol.F32ASpecs`, `Sol.B16BSpecs` and `Sol.B16ASpecs` check the broadcast values (they use
   `Sol.F32Comm`). `Sol.RedProbe` proves nothing: it prints where the executor stops on the row-sum
   kernel (`FAIL at site 54`, then `FAIL at site 337` twice), and `Sol.RedProbe128` prints the
   128-lane kernel's run for four lanes (the shuffles, shared store and load, barrier and output store
   each reaches).
   `Sol.ShflBfly` and `Sol.ShflTree` hold the two shuffle lemmas from "Reduction attempt", and
   `Sol.LoopRule` the loop rule, `Sol.NzShl` the grid-y divisor rewrite, and `Sol.PackGap` the proof that the
   loaded-word pack rule fails under TensorLean's current `Val.Agree` (item 3). `Sol.LoopProbe` proves nothing: it prints how far the executor gets
   into the window loop (see "Reduction attempt", items 1 and 2).
4. To regenerate an instance: `gen/dump_ptx.py OP` in an empty directory with
   `CUTE_DSL_ARCH=sm_120a CUTE_DSL_KEEP=ptx` (and `EW_DTYPE=f16` or `EW_DTYPE=f32`), then
   `gen/gen_binop.py OP <the .ptx> [bf16|f16]` (two inputs) or `gen/gen_unop.py OP <the .ptx> [bf16|f16]`
   (one input); for fp32, `gen/gen_f32bin.py OP <the .ptx>`, `gen/gen_f32un.py OP <the .ptx>` or
   `gen/gen_f32tern.py OP <the .ptx>` (three inputs); for a broadcast second input, dump with
   `EW_DTYPE=f32 EW_STEPS=1,0` and run `gen/gen_f32bcast.py OP <the .ptx>`; for a broadcast first
   input, `EW_STEPS=0,1` and `gen/gen_f32bcasta.py OP <the .ptx>`; for bf16 or fp16 broadcast,
   `gen/gen_b16bcast.py OP <the .ptx> [bf16|f16]` (`EW_STEPS=1,0`) or `gen/gen_b16bcasta.py`
   (`EW_STEPS=0,1`); for vector width 1, compile with `compile_kernel(f, dtypes, dt, (1, 1), 1, 1)` and
   run `gen/gen_v1f32bin.py OP <the .ptx>`, `gen/gen_v1f32un.py OP <the .ptx>` or `gen/gen_v1b16un.py OP <the .ptx> [bf16|f16]` (one input, `(1,)`), `gen/gen_v1f32tern.py OP <the .ptx>` or `gen/gen_v1b16tern.py OP <the .ptx> [bf16|f16]` (three inputs, `(1, 1, 1)`); for bf16 or fp16 three-input ops at vector width 8, `compile_kernel(f, (dt, dt, dt, dt), dt, (1, 1, 1), 1, 8)` and `gen/gen_b16tern8.py OP <the .ptx> [bf16|f16]`, or with all three inputs strided `(None, None, None)` and `gen/gen_b16ternss.py OP <the .ptx> [bf16|f16]`; for a strided fp32 input, `compile_kernel(f, (f32, f32), f32, (None,), 1, 4)` and `gen/gen_f32uns.py OP <the .ptx>` (bf16 or fp16: `compile_kernel(f, (dt, dt), dt, (None,), 1, 8)` and `gen/gen_b16uns.py OP <the .ptx> [bf16|f16]`); for two strided fp32 inputs, `compile_kernel(f, (f32, f32, f32), f32, (None, None), 1, 4)` and `gen/gen_f32binss.py OP <the .ptx>` (bf16 or fp16: `compile_kernel(f, (dt, dt, dt), dt, (None, None), 1, 8)` and `gen/gen_b16binss.py OP <the .ptx> [bf16|f16]`); for three strided fp32 inputs, `compile_kernel(f, (f32, f32, f32, f32), f32, (None, None, None), 1, 4)` and `gen/gen_f32ternss.py OP <the .ptx>`; for a contiguous first input and a strided second, `(1, None)` and `gen/gen_f32binm.py` (bf16 or fp16, vector width 8: `gen/gen_b16binm.py`), and for the reverse `(None, 1)` and `gen/gen_f32binn.py` or `gen/gen_b16binn.py`; for two outer dimensions, `compile_kernel(f, (f32, f32, f32), f32, (1, 1), 2, 4)` and `gen/gen_f32o.py OP <the .ptx>` (one input: `compile_kernel(f, (f32, f32), f32, (1,), 2, 4)` and `gen/gen_f32uno2.py OP <the .ptx>`); or `gen/gen_v1b16bin.py OP <the .ptx> [bf16|f16]`. `where` has no generator: dump it with `gen/dump_ptx.py where` (the condition goes in as `torch.bool`), and its node files come from the emitters `Sol/F32WSymX.lean` and `Sol/T16WSymX.lean`, its address lemmas from `gen/gen_f32w_eval.py` and `gen/gen_t16w_eval.py`.

`Sol/AddSymNodes.lean`, `Sol/UnSymNodes.lean`, `Sol/F32Nodes.lean`, `Sol/F32UNodes.lean` and
`Sol/F32TNodes.lean` (and `Sol/T16Nodes.lean` and `Sol/T16SNodes.lean`, from `Sol/T16SymX.lean` and `Sol/T16SSymX.lean`) were generated by the emitters in `Sol/AddSym.lean`, `Sol/UnSymX.lean`,
`Sol/F32SymX.lean`, `Sol/F32USymX.lean` and `Sol/F32TSymX.lean` from the executor's output, then given
the stored values as parameters.
