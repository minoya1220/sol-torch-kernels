# Formal verification of the add kernel with TensorLean

The bf16 elementwise add kernel (`add`, vector width 8, sm_120a PTX from main 4318cb4) is proved
correct in Lean 4 for every launch shape that meets the preconditions below. The proof is checked by
Lean's kernel and uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`):
no `sorry`, no new axioms, no `native_decide`.

The other kernels are not verified. See "Not covered".

## What is proved

`Sol.AddSym.add_bf16_every_element` in `sol/Sol/AddSymTheorem.lean`. Take a launch with `R` rows of
`n` bf16 elements, `W` windows of 8 elements per row (`n ≤ 8 W`), `T = R W` working threads and
`G` CTAs of 256 threads with `R W ≤ 256 G`. For every finished run of the kernel, in any
interleaving that TensorLean's grid semantics allows, element `k` of row `q` (`q < R`, `k < n`) ends
equal to `add.rn.bf16(a[q][k], b[q][k])`:

- in a full window (`8 (k/8) + 8 ≤ n`), as one half of the 32-bit output cell at
  `out + 2 q stride_out + 4 (k/2)`, which holds the packed pair of sums of the input cells at the same
  offsets in `a` and `b`;
- in the last, partial window, as the 16-bit cell at `out + 2 q stride_out + 2 k`.

`Sol.AddSym.add_bf16_symbolic`, the per-thread form it follows from, also proves that every byte at
least 8 bytes outside the output rows `[out, out + 2 (T/W) stride_out + 16 W)` is unchanged. The
8-byte margin comes from TensorLean's memory model, where one cell can be up to 8 bytes wide.

The spec terms (`vecSpec`, `tailSpec`) name only input cells at fixed addresses in the initial
memory and the bf16 add; a lemma per output position shows that the value the kernel stores equals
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
- The other kernels (GEMM, attention, reductions, the rest of the elementwise family). GEMM,
  attention and the reductions loop, and TensorLean's released executor does not handle loops;
  the paper's loop-invariant inference is not in the release. Softmax's PTX uses
  `sub.rn.f32.bf16`, which TensorLean's parser rejects.
- The step from the kernel's single-rounding `add.bf16` to torch's bf16 add, which rounds through
  fp32. They agree for addition (fp32 has more than 2·8 + 2 bits), a standard result not proved here.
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
3. The kernel has three paths per thread: exit, full vector window, or a tail of `m < 8` guarded
   stores. `Sol/AddSymPaths.lean` runs the executor on each (10 runs) and checks the result against
   the expected reads and writes by `decide`.
4. `Sol/AddSymEval.lean`, `Sol/AddSymSound.lean`: the symbolic addresses evaluate to the intended
   row and window offsets for any shape; reads stay in the input rows; no two threads write
   overlapping cells; store bases don't wrap.
5. `Sol/AddSymTheorem.lean`: the grid obligations and the two theorems.

`Sol/AddTheorem.lean` is an earlier proof for one fixed launch (2 rows of 16, one CTA), kept because
it is independent of the patch.

## Calibration

Two deliberately wrong builds of the PTX: one vector lane adds the wrong input element, and the
window offset shifts by 2 instead of 3. `Sol/AddSymCalib.lean` runs the proof's vector-path check on
both and `decide` proves it false, so the theorem cannot be built for either. The window bug also
fails all 8 tail checks; the lane bug sits only in the vector path and passes them, as expected.
The fixed-launch proof has the same calibration (`Sol/AddCalib.lean`).

## Rebuild

1. Clone TensorLean at 6d255d5 and apply `tensorlean-divsafe.patch` to `lean/`.
2. Install Lean 4.34.1 and build `lean/` (Mathlib builds from source if its cache is unreachable).
3. Copy `sol/` beside `lean/` and run `lake build Sol.AddSymTheorem Sol.AddTheorem`. Peak memory
   stays under 11 GB. `Sol.AddSymCalib` and `Sol.AddCalib` fail by design.

`Sol/AddSymNodes.lean` is generated by the emitter in `Sol/AddSym.lean` from the executor's output.
