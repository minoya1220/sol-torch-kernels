# The tensor-core path in TensorLean: mma.sync, ldmatrix, cp.async, and one GEMM k-step

This is the first step toward proving the GEMM and attention kernels. It adds Lean modules under
`sol/Sol/Tc/` (no change to the TensorLean fork: `tensorlean-fork.patch` is unchanged) and proves, on
TensorLean's own concrete semantics:

1. what `ldmatrix.sync.aligned.m8n8.x4.shared.b16` and `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32`
   do for a full warp, with the ISA's fragment layouts per lane (`LdMatrix.lean`, `Mma.lean`);
2. what `cp.async.cg.shared.global` (16 bytes, with src-size), `cp.async.commit_group`,
   `cp.async.wait_group n` and the CTA's completion of a copy do (`CpAsync.lean`);
3. one k-step of PR 28's GEMM kernel (matmul-tuner fbfb960, bf16, CTA tile 64x64x64, 3 stages,
   128 threads) against a spec written from the tile layouts, for every warp and every stage
   (`KStep.lean`).

Everything depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Correction to the starting assumption

TensorLean's released semantics already define all three instructions: `performCollective` in
`PtxSem/Semantics/WarpStep.lean` models `ldmatrix` (x1, x2, x4, `.trans`), `stmatrix` and
`mma.sync` (m16n8k16 and m16n8k8; exact arithmetic, rounding left to its error analysis), and
`ThreadStep.lean` models `cp.async` as an in-flight copy with commit groups and `wait_group`.
`MmaLayout.lean` has the fragment tables. What the release lacks, and the fork does not add yet, is
support in the certified symbolic executor and in the grid soundness theorem (a `CTAAuxSound` for
these collectives and async copies). So "modelling" here means proving the step facts a proof needs
on the existing semantics, then using them on the kernel.

## What the kernel's PTX uses

Read from the sm_120a PTX of the GEMM (`Sol/Tc/gemm_bf16_64x64x64_st3.ptx`) and of attention
(6114347): only `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32`, `ldmatrix...x4.shared.b16`
(attention also `.x4.trans`), `cp.async.cg.shared.global` with src-size, `commit_group` and
`wait_group 1`/`0`, and `bar.sync`. The GEMM computes each mma with a zero accumulator and adds the
result with `add.f32` (operand order alternating). Shared tiles use CuTe's `Swizzle<3,4,3>`
(`addr ^ ((addr >> 3) & 112)`); each warp owns a 32x32 piece of the 64x64 C tile; each 16-wide
k-step is 4 `ldmatrix` and 8 `mma`, software pipelined (the mmas of k-step j use fragments loaded
one k-step earlier).

## The step lemmas

- `ldmatrix_x4_perform`: when lane `8k + r` names the 16-byte aligned shared row of matrix `k` (no
  mbarrier there) whose 16-bit column `c` holds `V (8k + r) c`, every lane `l` gets, in its register `k`,
  the pair `V (8k + l/4) (2(l%4))`, `V (8k + l/4) (2(l%4) + 1)`; shared memory is untouched.
- `mma_perform`: when every lane's A, B elements are finite bf16 values `xa l i`, `xb l i` (at the
  register halves the ISA's table names) and its accumulators finite f32 values `xc l i`, lane `l`'s
  D register `i` is `xc l i + Σ_k A[r][k]·B[k][n]`, `(r, n) = cAt l i`, A's `(r, k)` taken from the lane
  and element `laneA`, `idxA` name (the inverted table, checked against TensorLean's `aAt`, `bAt`).
  The proof fills the semantics' 16x16 and 16x8 arrays with `(lane, index)` tags, decides the result
  once, and carries it to any values by `Array.map` naturality.
- `exec_cpAsync16`, `exec_cpAsyncCommit`, `exec_cpAsyncWait` (after `wait_group n` steps, none of the
  thread's copies older than its `n` newest groups is in flight), `performAsync_asyncCopy`, and
  `asyncCopy16_load`: a completed 16-byte copy of eight 16-bit cells is read back, cell by cell, by a
  16-bit shared load at the destination (what `ldmatrix` reads).

## The GEMM k-step

`Sol.Tc.Gemm.kstep` is about the kernel's instructions 479 to 582 in program order (PTX lines 547 to
714), as TensorLean's frontend parses them (`block_eq` checks the written-out list against the
parse by `rfl`). They load k-step 2's fragments, run k-step 1's 8 mmas and 32 adds, load k-step 3's
fragments, and run k-step 2's mmas and adds.

For warp `w < 4` and stage `s < 3`, given:

- shared memory holds A's tile `A m k` at `8192 s + swz (128 m + 2 k)` and `Bᵀ`'s tile `Bt n k` at
  `24576 + 8192 s + swz (128 n + 2 k)` (`m, n, k < 64`), with no mbarrier in it;
- each lane `l` holds the row addresses `%r667 = 8192 s + 2048 (w % 2) + 128 (l % 16) + 16 (l / 16)` and
  `%r666 = 24576 + 8192 s + 1024 (w / 2 % 2) + 128 (l % 8) + 16 (l / 8 % 2) + 2048 (l / 16)`, the
  fragments of k-step 1 in `%r76`-`%r91` (as `ldmatrix` loads them), the 32 accumulators in
  `%r239`-`%r298` holding `C m n`, and an f32 zero in `%r234`,

running the block for the warp's 32 lanes ends with no error, each lane's 32 output accumulators
(`%r415 + 8q + e`) holding `C m n + Σ_{k<16} A m (16+k) · Bt n (16+k) + Σ_{k<16} A m (32+k) · Bt n (32+k)`
for its element `(m, n) = (rowOf w (q/4) (cAt l e).1, colOf w (q%4) (cAt l e).2)`, and k-step 3's
fragments in `%r391`-`%r398` and `%r403`-`%r410`. `cOwner_spec` and `cElemOf_spec` show that these
`(m, n)` cover the 64x64 C tile exactly once over the 4 warps, 32 lanes, 8 mmas and 4 accumulators.

The proof runs the block in six segments (`KStepW<w>S<s>.lean`, generated by `gen/gen_tc_kstep.py`):
one rewrite per instruction, each lane's addresses and fragment indices checked by `decide` over the
32 lanes, then the sums put in the spec's form with `mmaAcc_frag` and `ring_nf`. Each of the 12
warp-and-stage files checks in about 70 s on 4 cores.

### What it assumes

- **Lockstep.** `blockRun` runs the block one instruction at a time for all 32 lanes, collectives by
  TensorLean's `performCollective`, other instructions by its thread step `exec`, with shared state
  fixed. TensorLean's CTA semantics interleave the lanes' own instructions; for this block (register
  instructions plus `ldmatrix` reads) every interleaving reaches the same registers, but that is not
  proved here. It is part of the grid-level work below.
- **The block's inputs.** The row addresses, the k-step 1 fragments, the accumulators and the zero
  register are hypotheses. In the kernel they come from the loop's previous iteration, its tail
  (PTX lines 715 to 736) and the prologue; the full proof has to establish them as a loop invariant.
- **Exact arithmetic.** As everywhere in TensorLean, `mma.sync` and `add.f32` are exact; the stated
  values are the ideal results (rounding is TensorLean's error analysis, not covered).
- **One CTA's view.** The shared tiles are a hypothesis; that the kernel's `cp.async` copies put them
  there (with `wait_group` and `bar.sync` ordering) is not proved yet; `CpAsync.lean` has the step facts.

### Calibration

`TcCalibSwzMask`, `TcCalibBFrag` and `TcCalibAccReg` run the real proof script on mutants of the
block and fail by design: the A swizzle mask 112 changed to 96 (the `decide` on the ldmatrix rows
fails), the first mma's B registers swapped (the `decide` on its fragment's k index fails), and the
first accumulator add reading `%r240` for `%r239` (the output value does not match).

## What is left for the full GEMM proof, and its size

Rough sizes, from the reduction work in `VERIFICATION.md` and this step:

1. **CTA soundness for the tensor-core collectives and cp.async** (a `CTAAuxSound` instance, like
   `WarpShared.lean`): lanes may run their own instructions in any order; `ldmatrix`/`mma` results must
   agree with the per-thread simulation's environment; async copies complete in any order allowed by
   the groups. Needs a shared-memory invariant indexed by barrier phase, because the 3 stages are
   rewritten every iteration (the reduction proofs never needed one). Largest part: about 3,000 to
   6,000 lines, one to three weeks.
2. **Executor support** for `ldmatrix`/`mma` results as environment values in `StmtCert` and
   `PureCert` (as the fork did for `shfl`): core files owned by the PR 37 thread; about 500 to
   1,500 lines, a few days.
3. **The loop**: the main loop over k-tiles with its pipeline invariant (stage index, commit groups,
   carried fragments), on `Sol/LoopRule.lean`; a few days.
4. **Per-kernel blocks**: the other k-step blocks, the prologue, the loop tail, and the epilogue
   (fragments to shared, barrier, 16-byte global stores with bounds predicates), by the generators
   here; one to three days.
5. **Grid level**: tile bounds (zero-filled copies past M, N, K), several CTAs, `GridSoundVal`; a few days.

In all, roughly three to six weeks of work like this for the one GEMM configuration; the other tile
configurations then follow by regenerating the per-kernel parts. Attention adds `ldmatrix.trans`,
online softmax (`ex2.approx`, a reduction across the quad) and a second mma chain, and would reuse 1 to 3.

## Rebuild

As in `VERIFICATION.md` (TensorLean at 6d255d5, `tensorlean-divsafe.patch`, `tensorlean-fork.patch`,
Lean 4.34.1), then from `sol/`: `lake build Sol.Tc.KStep Sol.Tc.CpAsync` (the 12 `KStepW*S*` modules
take about 70 s each and 2.5 GB). `Sol.Tc.TcCalibSwzMask`, `Sol.Tc.TcCalibBFrag` and
`Sol.Tc.TcCalibAccReg` fail by design. To regenerate: `lake env lean Sol/Tc/BlockProbe.lean > items.txt`,
then `gen/gen_tc_block.py items.txt Sol/Tc/GemmBlock.lean` and
`gen/gen_tc_kstep.py items.txt W S Sol/Tc/KStepW<W>S<S>.lean` for each warp and stage.
