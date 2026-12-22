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

## CTA-level soundness (second milestone)

The fork's CTA framework (`GridSoundVal.CTAAuxSound`, with each thread's `SymStmt.toThreadSim`)
already covers every interleaving of a CTA's threads, so no separate "lockstep equals interleaved"
theorem is needed: a kernel needs a per-thread derivation and a `CTAAuxSound`. What it did not
cover is a warp collective inside a loop: a collective's results are valuation variables keyed by
the instruction's site, one value per site, and the GEMM's `ldmatrix` and `mma.sync` sit in the
k-tile loop.

New modules, all proved with the standard axioms:

* `Sol/Tc/SymTc.lean`: a copy of the fork's `SymStmt` judgment, `SymCont`, their one-step
  soundness and `toThreadSim`, as `SymStmtT`, with rules for `ldmatrix`, `mma.sync` and `cp.async`.
  Their values are valuation items `tcVar site role j n`, where the occurrence `n` is the value of a
  key register at that site (the loop counter; `K` says which register, per site), so each
  iteration has its own values. `ofSymStmt` turns the fork's derivations of stretches with no
  tensor-core instruction into `SymStmtT` ones, so the fork's certifier still does those.
* `Sol/Tc/WarpTc.lean`, `WarpGroup.lean`, `WarpLdm.lean`, `WarpBar.lean`: the warp step.
  `warp_sound_ldm`, `warp_sound_mma` and `warp_sound_bar` show that one CTA step performing a warp's
  `ldmatrix.x4`, `mma.sync.m16n8k16` (bf16, f32) or `bar.sync` restores every lane's thread
  invariant, given the data it reads and that the valuation's result items read as what it
  computes (from `ldmatrix_x4_perform` and `mma_perform`).
* `Sol/Tc/CtaTc.lean`: `CTAAuxSound.ofTc`, the CTA obligation for such kernels, from a CTA
  invariant `P` over the threads and a shared-memory invariant `Q`, and their upkeep.
* `Sol/Tc/CpaTc.lean`: `hasync_of_copies` reduces the async obligation, for `cp.async` copies, to
  what a completed copy does to `Q`.

One core change was needed: an async completion reads global memory, and the fork's
`async_sound` had no fact that global memory still holds the launch's data, so no proof could say
what a `cp.async` brings into shared memory. `tensorlean-async-reads.patch` (16 changed lines in
`GridSoundVal`, `GridBridge`, `WarpBfly2` and `WarpShared`) gives `async_sound` the same
read-footprint fact a thread step gets, from the grid invariant. The fork builds with it, and the
existing instances only take one more ignored argument. `CtaTc` and `CpaTc` need it.

### What it assumes

* The kernel's warps lie wholly in the CTA (`n % 32 = 0`); its warp collectives are only those three
  (`hcoll`); a site names one instruction (`huniq`).
* For each warp step at `ldmatrix` or `mma.sync`, the kernel shows the data the step reads (rows,
  alignment, registers' bf16 halves) and that the valuation's items read as the result. This is where
  the kernel's own invariants enter.

## What is left for the full GEMM proof, and its size

1. **The GEMM's invariants** (`P`, `Q` for `CTAAuxSound.ofTc`): where each warp stands in the
   pipeline relative to the barriers and `cp.async.wait_group`, that the lanes of a warp meet at a
   collective in the same iteration, and what each stage's shared cells hold by k-tile as the
   3 stages are refilled. This is the barrier-phase shared-memory invariant; it is specific to the
   kernel and is the largest part: about 2,000 to 4,000 lines, one to two weeks.
2. **The derivation of the GEMM body** as `SymStmtT`: a checker over `seq` and the loop that hands
   stretches without tensor-core instructions to the fork's `symExecStmt` and applies the new rules
   at the others, with the key register for the loop's sites; a few days. No core change.
3. **The valuation**: the items' values (rows read, products) by occurrence, built stage by stage as
   `Sol/WarpEnv.lean` does for shuffles, and the facts `hldm` and `hmma` ask for, from the k-step
   lemmas of the first milestone; a few days.
4. **Per-kernel blocks** (other k-step blocks, prologue, loop tail, epilogue) by the generators
   here, and the grid level (tile bounds, several CTAs, `GridSoundVal`); about a week.

In all, roughly two to four weeks for the one GEMM configuration from here; the other tile
configurations then follow by regenerating the per-kernel parts. Attention adds `ldmatrix.trans`,
online softmax and a second mma chain, and reuses the framework above.

## Rebuild

As in `VERIFICATION.md` (TensorLean at 6d255d5, `tensorlean-divsafe.patch`, `tensorlean-fork.patch`,
Lean 4.34.1), then `tensorlean-async-reads.patch` (for `CtaTc` and `CpaTc`), then from `sol/`:
`lake build Sol.Tc.KStep Sol.Tc.CpAsync Sol.Tc.CpaTc` (the 12 `KStepW*S*` modules
take about 70 s each and 2.5 GB). `Sol.Tc.TcCalibSwzMask`, `Sol.Tc.TcCalibBFrag` and
`Sol.Tc.TcCalibAccReg` fail by design. To regenerate: `lake env lean Sol/Tc/BlockProbe.lean > items.txt`,
then `gen/gen_tc_block.py items.txt Sol/Tc/GemmBlock.lean` and
`gen/gen_tc_kstep.py items.txt W S Sol/Tc/KStepW<W>S<S>.lean` for each warp and stage.
