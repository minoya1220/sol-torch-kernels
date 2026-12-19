# Formal verification of elementwise kernels with TensorLean

Three bf16 elementwise kernels from main 4318cb4 (`add`, `sub`, `mul`; vector width 8, both inputs
contiguous along the row, sm_120a PTX) are proved correct in Lean 4 for every launch shape that meets
the preconditions below. Lean's kernel checks the proofs, and they use only Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`): no `sorry`, no new axioms, no `native_decide`.

The other kernels are not verified. See "Not covered".

## What is proved

`Sol.EwAdd.every_element`, `Sol.EwSub.every_element` and `Sol.EwMul.every_element`, each an
instance of `Sol.AddSym.binop_bf16_every_element` (`sol/Sol/AddSymTheorem.lean`). Take a launch with
`R` rows of `n` bf16 elements, `W` windows of 8 elements per row (`n ≤ 8 W`), `T = R W` working
threads and `G` CTAs of 256 threads with `R W ≤ 256 G`. These are the values the builder passes.
For every finished run of the kernel, in any interleaving that TensorLean's grid semantics allows,
element `k` of row `q` (`q < R`, `k < n`) ends equal to `op.rn.bf16(a[q][k], b[q][k])`:

- in a full window (`8 (k/8) + 8 ≤ n`), as one half of the 32-bit output cell at
  `out + 2 q stride_out + 4 (k/2)`, which holds the packed pair of results for the input cells at the
  same offsets in `a` and `b`;
- in the last, partial window, as the 16-bit cell at `out + 2 q stride_out + 2 k`.

`Sol.AddSym.binop_bf16_symbolic`, the per-thread form these follow from, also proves that every byte
at least 8 bytes outside the output rows `[out, out + 2 (T/W) stride_out + 16 W)` is unchanged. The
8-byte margin comes from TensorLean's memory model, where one cell can be up to 8 bytes wide.

The spec terms (`vecSpec`, `tailSpec`) name only input cells at fixed addresses in the initial
memory and the operation; a lemma per output position shows that the value the kernel stores equals
them.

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

## Not covered

- Misaligned pointers or strides. The kernel has a path for them (it loads 16-bit halves and packs
  them); TensorLean's executor rejects packing loaded halves, so that path is outside this proof.
- Other dtypes, broadcast or strided inputs, other arities: each is a different compiled kernel.
- The other 55 or so elementwise ops. `maximum` and `minimum` compile through fp32 with NaN handling,
  `div` and the math functions through fp32 or approximations, and unary ops have one input, so each
  needs its own template; the generator handles only ops whose PTX is the add kernel's with the
  `add.bf16` opcode replaced.
- GEMM, attention and the reductions. They loop, and TensorLean's released executor does not handle
  loops; the paper's loop-invariant inference is not in the release. Softmax's PTX uses
  `sub.rn.f32.bf16`, which TensorLean's parser rejects.
- The step from the kernel's single-rounding `op.bf16` to torch, which computes in fp32 and rounds to
  bf16. For `+`, `-` and `×` these agree because fp32 has at least 2·8 + 2 bits of precision
  (Figueroa, 1995), a standard result not proved here.
- The vector path reads inputs as 32-bit cells split into halves and the tail path as 16-bit cells;
  the proof does not relate the two views of the same bytes.
- Trust base: TensorLean's PTX semantics, as in the paper. The PTX is the CuTe DSL's output; the
  proof says nothing about the Python source or the driver's SASS.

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
   stores. `Sol/AddSymNodes.lean` records the 10 runs' writes and reads with the operation left
   open; `PathsOk` in `Sol/AddSymPaths.lean` states that a kernel's runs match them.
4. `Sol/AddSymEval.lean`, `Sol/AddSymSound.lean`: the symbolic addresses evaluate to the intended
   row and window offsets for any shape; reads stay in the input rows; no two threads write
   overlapping cells; store bases don't wrap.
5. `Sol/AddSymTheorem.lean`: the grid obligations and the generic theorems, for any kernel body and
   operation that satisfy `PathsOk`.
6. `gen/gen_binop.py` emits one instance file per op (`Sol/EwAdd.lean` and so on): the kernel body
   from its PTX, the operation, and `PathsOk` proved by `decide`. Nothing in the generator is trusted:
   a wrong PTX or operation fails the build.

`Sol/AddTheorem.lean` is an earlier proof of add for one fixed launch (2 rows of 16, one CTA), kept
because it is independent of the patch.

## Calibration

`Sol/AddSymCalib.lean` runs the vector-path check of `PathsOk` on three wrong inputs, and `decide`
proves it false on each, so no theorem can be built for them: a build where one vector lane adds the
wrong input element, a build whose window offset shifts by 2 instead of 3 (it also fails all 8 tail
checks), and the sub kernel paired with add's operation. The fixed-launch proof has the same build
calibration (`Sol/AddCalib.lean`).

## Rebuild

1. Clone TensorLean at 6d255d5 and apply `tensorlean-divsafe.patch` to `lean/`.
2. Install Lean 4.34.1 and build `lean/` (Mathlib builds from source if its cache is unreachable).
3. Copy `sol/` beside `lean/` and run `lake build Sol.EwAdd Sol.EwSub Sol.EwMul Sol.AddTheorem`. Peak
   memory stays under 11 GB. `Sol.AddSymCalib` and `Sol.AddCalib` fail by design.
4. To regenerate an instance: `gen/dump_ptx.py OP` in an empty directory with
   `CUTE_DSL_ARCH=sm_120a CUTE_DSL_KEEP=ptx`, then `gen/gen_binop.py OP <the .ptx>`.

`Sol/AddSymNodes.lean` was generated by the emitter in `Sol/AddSym.lean` from the executor's output,
then given the operation as a parameter.
