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

The proof is one symbolic run of the block for all warps and stages (`KRun.lean`, `KStep.lean`). A table
says what each register holds in every lane, with `w`, `s` and the lane as arguments; `step` reads and
writes it for each of the block's five instruction kinds, and `run_sound` turns a run of the table into a
run of the block by the semantics. The kernel evaluates the run once (`block_run`). Where the values
matter there are finite checks over the 4 warps, 3 stages and 32 lanes: each `ldmatrix` address is a row
of the tile layout (`rowOK`), and the elements a lane reads from such rows are the ISA's (`fragA_ok`,
`fragB_ok`). The two files check in about 30 s.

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

`TcCalib.lean` runs the same check on three mutants of the block and fails by design: the A swizzle mask
112 changed to 96 (the run stops at the first `ldmatrix`), the first mma's B registers swapped (it stops at
that mma), and the first accumulator add reading `%r240` for `%r239` (it stops at that add).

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
* `Sol/Tc/CtaTc.lean`: `CTAAuxSound.ofTc`, the CTA obligation for such kernels whose only
  operations in flight are `cp.async` copies, from one invariant `P` over the CTA's threads and its
  CTA-local state together, and its upkeep. Copy completions are proved here (a copy writes no
  register), so the kernel only shows what a completed copy does to `P`.

One core change was needed: an async completion reads global memory, and the fork's
`async_sound` had no fact that global memory still holds the launch's data, so no proof could say
what a `cp.async` brings into shared memory. `tensorlean-async-reads.patch` (16 changed lines in
`GridSoundVal`, `GridBridge`, `WarpBfly2` and `WarpShared`) gives `async_sound` the same
read-footprint fact a thread step gets, from the grid invariant. The fork builds with it, and the
existing instances only take one more ignored argument.

Two more core changes came out of the GEMM itself (third milestone, below):

* `tensorlean-cta-shared.patch` (61 lines added, 29 removed, in `GridSoundVal`, `WarpBfly2`,
  `WarpShared`): the CTA invariant `ctaInv` also sees the CTA-local state. The fork kept what
  shared memory holds (`localInv`) apart from where the threads stand (`ctaInv`). That fits a
  kernel whose shared cells are each written with one value, but the GEMM refills each of its 3
  stages with a new k-tile, and which k-tile a stage holds when a warp reads it follows only from
  where every warp stands relative to the barriers and waits. Two obligations for steps that change
  only the CTA-local state are new (`cluster_cta`, `clc_cta`), and `async_cta` now sees the
  completed copy. Kernels that keep the default `ctaInv` are unaffected; the two instances with
  their own `ctaInv` add two one-line fields.
* `tensorlean-ldv-shared.patch` (in `GridSoundVal`, `StepVal`, `FootprintCert`, `WarpBfly2`,
  `WarpShared`): `ShLoadAt`, the CTA proof's statement of what a thread's shared load reads, gains
  a clause for vector `ld.shared` into 32-bit registers (the GEMM's epilogue reads its output tile
  back with `ld.shared.v4.b32`). `instrIsNoCollAsync` now also rejects vector `ld.shared` (no
  kernel in the repository uses one besides the GEMM), so the existing instances prove the new
  clause from their instruction checks.

Both apply on top of the async-reads patch, in that order, and the whole fork (`PtxSem`,
`Reconstruct`, `Frontend`, `Spec`, `ProofCore`) builds with all three. The new modules need all three.

### What it assumes

* The kernel's warps lie wholly in the CTA (`n % 32 = 0`); its warp collectives are only those three
  (`hcoll`); a site names one instruction (`huniq`); its thread steps issue no async operation but
  `cp.async` copies (`hthread_copies`).
* For each warp step at `ldmatrix` or `mma.sync`, the kernel shows the data the step reads (rows,
  alignment, registers' bf16 halves) and that the valuation's items read as the result. This is where
  the kernel's own invariants enter.

## The GEMM body through the checker (third milestone)

* `SymStmtT` gains rules for the GEMM's remaining instruction kinds: `cp.async.commit_group`,
  `cp.async.wait_group` and the shared zero-fill stores (`st.shared.v4`), which change no register
  (`symStmtT_noReg`); the epilogue's `st.shared.b64` (`instr_stshw`, `st.shared` of any width, with
  its address and value as valuation items as for the fork's 32-bit rule); and its
  `ld.shared.v4.b32` (`instr_ldvsh`, element `j` read as item `.warpValue site 2 (2 + j)`, justified
  by the new clause of `ShLoadAt`).
* `pathExecT` (`Sol/Tc/PathExecT.lean`) dispatches to these, with tables for the epilogue's shared
  accesses, and `pathExecT_sound` covers them.
* `Sol/Tc/GemmRun.lean` runs it on the GEMM: one launch (M = N = 64, K = 256: four k-tiles and
  two trips round the main loop, one CTA), a recording run along lane 0's branches that fills the
  tables (68 `ldmatrix` occurrences, 128 `mma.sync`, 32 `cp.async`, 8 vector loads, 16 wide stores),
  and `chk`, the proved checker on those tables with branch decisions every one of the 128 lanes
  takes the same way. Evaluated, `chk` accepts the whole body, prologue to epilogue.

### The trace, kernel-checked (2026-12-24)

* `Sol/Tc/TraceSim.lean`: `traceSim`, a `ThreadSim` along one fixed trace `S` of the body (each
  state a continuation, symbolic registers, exited or not). A thread's simulation state is its
  place `k` in the trace, so the CTA invariant can say where each thread stands. Proved from
  hypotheses on `S` (it starts at the body, steps by `tstep`, ends with nothing left to run) and a
  `SymStmtT` derivation for each instruction step.
* `Sol/Tc/TrWarp.lean`, `Sol/Tc/CtaTr.lean`: the `ldmatrix`, `mma.sync` and `bar.sync` warp steps
  and the CTA obligation (`CTAAuxSound.ofTrace`) with each lane's simulation the trace one.
* `Sol/Tc/CodedTrace.lean`: the trace with each continuation statement stored as its place in the
  body (`Frame`), proved to step as `tstep` does (`ctstep_sound`); `stretchOK` checks that `n`
  steps from one stored state reach another, and the trace facts `TraceSim` needs follow from a
  run that ends with an empty continuation (`codedS_next`, `codedS_end`, `codedS_after`,
  `codedS_exc`).
* `Sol/Tc/Lit.lean`: `#lit`, which evaluates a term and defines its value as a literal.
  `Sol/Tc/GemmLit.lean` records the checker's tables and the trace's states every 200 steps as
  literals, so the kernel reads them instead of recomputing the recording run.
* `Sol/Tc/GemmTr00.lean` … `GemmTr16.lean`: the 3,276 steps of the GEMM's trace checked by the
  kernel (`decide +kernel`) in 17 stretches; `Sol/Tc/GemmTrace.lean` puts them together
  (`gemm_run`, axioms `propext` and `Quot.sound`) and states the trace facts for `gemmS`.

### The CTA invariant, structural part (2026-12-24)

* `Sol/Tc/GemmInv.lean`: `GInv`, the invariant over the 128 threads by their places `ks i` in the
  trace: each thread at its place (`TInv`, or the start), its copy-group count the commits before
  its place plus a fixed offset, all threads in one barrier phase (between two barriers, or arrived
  at the next and waiting) with the barrier's round listing the warps that arrived, every copy in
  flight the latest to its 16-byte chunk in a group not yet waited for, and, until the epilogue, a
  chunk whose latest copy is done holding the global data it read. The places of each kind are
  checked against the kernel-checked table.
* `Sol/Tc/GemmThread.lean` (`thread_step`), `Sol/Tc/GemmCta.lean` (`bar_cta`, `copy_cta`,
  `cluster_cta`, `thread_copies`), `Sol/Tc/GemmWarp.lean` (`warp_cta`): every kind of CTA step
  keeps it. `Sol/Tc/MemWin.lean`: a load inside a 16-byte-aligned window reads only the cells that
  start and end in it, so a 16-byte copy gives its destination the source's loads and copies away
  from a window leave its loads alone.
* `Sol/Tc/GemmCtaSound.lean`: `gemmCta`, the GEMM's `CTAAuxSound` from `CTAAuxSound.ofTrace`.
  Axioms: `propext`, `Classical.choice`, `Quot.sound`. Its hypotheses are the data facts: the
  `ldmatrix`, `mma.sync` and shuffle values (`hldm`, `hmma`, `hshfl`), the epilogue's shared loads
  (`hshl`), the copies' addresses (`hcpa`: what `cp.async` issues; aligned and disjoint per thread
  and chunk; in the read footprint), and the trace simulation's own (`hinit`, `hinstr`, `hdec`).

### The main loop's data facts (2026-12-24)

* `Sol/Tc/GemmAddr.lean`, `Sol/Tc/GemmCpa.lean`: each copy's shared and global addresses by thread
  and place, from the checker's recorded terms. Kernel checks over the 128 threads: 16-byte
  aligned, and distinct threads or stage chunks write distinct 16-byte chunks. `cpa_issue`: what a
  copy issues (`hcpa`).
* `Sol/Tc/GemmLdTab.lean`, `Sol/Tc/GemmRead.lean`: for each of the 68 `ldmatrix` places and each
  thread, the copy that wrote the row it names, with the pipeline's conditions checked by the
  kernel (issued and waited for before the phase's opening barrier, not overwritten before its
  closing one); `ld_holds`: under the invariant the row holds that copy's global values.
* `Sol/Tc/LdmExec.lean`: a performed warp `ldmatrix` gives each lane's row address, cell and
  columns, so `hldm` now takes them from the warp step.
* `Sol/Tc/GemmEnv.lean`: the valuation, by layers: the shuffle (0), the rows from global memory
  through the copy table, the tid-only addresses and sizes, the `mma` operands as their recorded
  terms value them, and the products. It agrees with the checker's recorded terms (`hcpaT`,
  `hldmT`, `hmmaT`).
* `Sol/Tc/GemmLdmData.lean` (`ldm_data`), `Sol/Tc/GemmMmaTab.lean` and `Sol/Tc/GemmMmaData.lean`
  (`mma_data`), `Sol/Tc/GemmShflTab.lean` and `Sol/Tc/GemmShflData.lean` (`shfl_data`): `hldm`,
  `hmma` and `hshfl`. A lane's occurrence is the same at its trace place and its invariant place
  (an integer agrees with a register value in one way only), and a site's places lie in distinct
  phases, so a warp's lanes share one place.
* Assumed of the launch and memory so far: not clustered; the 16-bit loads of global memory fit
  16 bits; each copy's global source holds finite bf16 values.

### The epilogue's exchange, and the obligation with its valuation (2026-12-24)

* `Sol/Tc/GemmInv.lean`: `GInv` gets `epi` (`EpiOK`): each `st.shared.b64` a thread has made left
  its 64-bit cell at the address the valuation gives the store, no cell starting inside it, and the
  valuation's value. `Sol/Tc/StCell.lean`: what a 64-bit store leaves in memory.
  `Sol/Tc/GemmEpi.lean` (`epi_thread`): a thread step keeps it; barrier, cluster, copy and warp steps
  keep it in `GemmCta.lean` and `GemmWarp.lean` (no copy is in flight from phase 7 on).
* `Sol/Tc/GemmEpiTab.lean`: the stores' and loads' addresses by thread and site, kernel-checked: the
  stores 8-aligned and 8 bytes apart, each load element inside the cell of the store `wrT` names.
* `Sol/Tc/GemmEnv.lean`: the valuation `envV` is the main loop's (`envP`) with the epilogue's items
  on top. `Sol/Tc/GemmEpiData.lean`: `shl_data` (`hshl`) and the store address facts.
* `Sol/Tc/GemmCtaV.lean`: `gemmCtaV`, the GEMM's `CTAAuxSound` for `envV` with every data fact
  discharged. Axioms: `propext`, `Classical.choice`, `Quot.sound`. It takes: the launch is not
  clustered; global memory's 16-bit loads fit 16 bits; each copy's source holds finite bf16 values;
  the trace simulation's facts `hinit`, `hinstr`, `hdec`, `hW`, `hWc`; and the read footprint `hR`.

### The CTA obligation closed (2026-12-24)

`Sol.Tc.GemmInstr.gemmCtaFull` is `CTAAuxSound` for CTA `c` of the launch, with the valuation
`envV`, the read footprint `R_env` and the write list `W_all`, and every fact of the trace
simulation proved. Its only hypotheses are on the launch and the input memory:

- `FixedLaunch Lg`: one CTA of 128 threads, no clusters, and the parameter bytes that `pval`
  names (the problem shape).
- `hM16`: a 16-bit load from global memory gives a value that fits 16 bits.
- `hMb`: each copy's source cells hold finite bf16 values.

The pieces:

- `GemmLaunch`: the fixed launch fits the kernel summary; the decoded constants, the register map
  (`hce`) and the branch decisions (`hdec`) are sound.
- `GemmIex`: each instruction's executor result has no `ite` guards, and has reads or store ranges
  only at a `cp.async` or a `st.global.v`.
- `GemmFoot`: each copy's 8 cells are its source plus `2c`, the source below `2^60`; the four
  output stores' address terms are below `2^60` and their ranges at most 64 bytes (from the trace
  state at chunk 16).
- `GemmInstr`: the recorded shuffle, `ld.shared.v` and `st.shared` terms evaluate as `envV` says;
  `envV` extends the grid valuation; every read of the trace lies in `R_env i`, thread `i`'s copy
  source cells; then `hinstr` is `pathExecT_sound` with the footprint widened (`SymStmtT.mono_R`).
  `hinit` comes from the initial registers, and `W_all` is the union of the trace's writes over its
  3277 places.

### The grid theorem (2026-12-24)

`Sol.Tc.GemmGrid.gemm_grid` is `sgrid_finished_finalMem_sound_of_noClc` for the launch: after any
finished run from launch, global memory's cells are disjoint, each output write's 4-byte cell holds
a value that agrees with the write's symbolic value under `envV`, and every cell outside the writes
holds what it held at launch. Beyond `gemmCtaFull`'s hypotheses it assumes of the input memory
that its cells are disjoint and at most 8 bytes (`CellsDisjoint`, `CellsLe8`) and that no cell
straddles the C tile's start `cB`.

- Global writes come only from `st.global.v` (the executor's cases, and no scalar `st.global` in the
  body), which run only at places 3208, 3231, 3254 and 3274.
- A kernel check on the trace state at chunk 16 (about 30 s) gives those places' 16 writes per
  thread: 32-bit, unguarded, tid-only addresses, each 4-aligned in `[cB, cB + 8192)`, all 2048
  distinct.
- The copies read `[aB, cB)`, so reads and writes are disjoint, and two overlapping writes are the
  same cell.

### The function (2026-12-24)

`Sol.Tc.GemmOut.gemm_correct`: after any finished run from launch, the 4-byte C cell at row `r`,
columns `cc` and `cc + 1` (`cc` even) holds exactly the pair of bf16 values `Cval r cc` and
`Cval r (cc + 1)`, where `Cval r cc = Σ_{k<256} A[r][k] · B[cc][k]` over the global bf16 values of
A and B. So the kernel computes `C = A·Bᵀ` for the 64×64 tile with `K = 256`. Hypotheses: those of
`gemm_grid`.

This is correctness in TensorLean's exact arithmetic: `mma.sync`, `add.f32` and the
`cvt` to bf16 are all modelled without rounding ("rounding belongs to its error analysis"). It
pins down which products are summed and where each sum lands; the rounding error is
`gemm_tol`'s (below).

- `GemmFrag`: every `mma` fragment element is the global bf16 cell of the `ldmatrix` row it came
  from (tables of the copies' sources and the rows' addresses, about 90 s and 10 GB: build alone);
  each `mma` product is row `RA + r` of A against row `RB + c + 8 bo` of B over its 16-column
  k-chunk. Each `mma` site and occurrence covers k-chunk `4 n + p` (`p` its place in the loop
  body), so the 16 chunks of 0..255 are each used once. The last iteration's prefetch `ldmatrix`
  loads a stale chunk that no `mma` reads.
- `GemmOutTab`: an add tree's value is its leaves' exact sum; the 16 output writes (`wrLit`); the
  check that each output column is a tree of 16 products of row `r` of A against row `c` of B, one
  per k-chunk, run in `GemmOutP0` to `GemmOutP7` (about 40 s each; build one at a time).
- `GemmCover`: the steps at the output places record exactly those writes, and their 2048
  addresses are the C tile's 2048 cells.
- `GemmOut`: each write's value (`out_val`), coverage (`cover`), and `gemm_correct`.

### Every launch of full tiles, with batches (2026-12-25)

*Since 2026-12-31 the modules of this section and the next two (`Gemm*G`, `Gemm*E`) are written once for K = 192,
256 and 512, and `gemm_correct` is a corollary of the edge-tile theorem: see "One text for every K" below. The numbers
here are those of K = 256, and the steps of the exactness proof listed below are now those of the `Gemm*E` files.*

`Sol.Tc.GemmOutG.gemm_correct` states the same function for every launch in `LaunchG`: an
`m × n × l` grid of CTAs with `1 ≤ m, n, l ≤ 128`, `K = 256`, `l` batches stored one after another
(A row-major `64m × 256` per batch at `pA`, B row-major `64n × 256` per batch at `pB`, C row-major
`64m × 64n` per batch at `pC`), the three bases 16-byte aligned and below 2^40, the kernel's
parameter bytes as `pvalL` lists them (batch strides `64m·K`, `64n·K`, `64m·64n` elements), one
128-thread block shape and no clusters. After any finished run, batch `b`'s C cell at row `R`,
columns `Cc` and `Cc + 1` (`Cc` even) holds the bf16 pair of row `R` of batch `b` of A against rows
`Cc` and `Cc + 1` of batch `b` of B, `CvalG R' Cc' = Σ_{k<256} A[R'][k] · B[Cc'][k]` on the stacked
rows `R' = 64 m b + R`, `Cc' = 64 n b + Cc`, read from global memory. Hypotheses: 16-bit loads fit
16 bits; A and B hold finite bf16 values; cells disjoint and at most 8 bytes; A and B lie outside C;
no cell straddles C's bounds. Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Batches were added afterwards: two more symbols, the batch index `cz` and the batches after it
`dz` (bound 127), with `ctaid.z` mapped to `cz`. The re-recorded trace's 17 stretches kept the same
peak (12.9 GB). The grid module's write and copy-source checks grew past memory in one piece, so
they run by quarters of the block (about 60 s and 9.6 GB each).

How the one-tile proof was lifted:

- `Poly`, `PolyEval`, `PolySound`: integer polynomials over seven symbols (the CTA's `x` and `y`,
  the tiles after it in each direction, and `pA/16`, `pB/16`, `pC/16`), with interval bounds, and
  `pev`, which evaluates a symbolic term to a polynomial when the bounds show no 64-bit wrap
  (`pev_sound`).
- `GemmRunG`, `TcK256/GemmLit`, `TcK256/GemmTr00` to `GemmTr16`, `GemmTraceG`: the body re-recorded and
  kernel-checked with those symbols in place of constants; lane-uniform registers become
  polynomials and every branch decision comes from a polynomial constant (`decAllG_sound`). The 17
  stretches take 66 to 127 s each and up to 12.9 GB: build them one at a time.
- The structural modules (now `GemmPosE` to `GemmCtaSoundE`) build unchanged from the one-tile ones.
  The address, valuation and side-condition modules (now `GemmAddrE` to `GemmInstrE`) take the copy
  sources as polynomials; `gemmCtaFull` closes the CTA obligation for every CTA of a `LaunchG`
  launch.
- `GemmGridG`: every output write is a 4-aligned
  polynomial inside C and every copy reads A or B,
  so `gemm_grid` holds for the whole grid. Distinct CTAs' writes are not checked to be disjoint;
  the final step uses instead that every write to a cell carries that cell's value.
- `GemmFragG`: every copy source is a tile base (`pA + 32768 (m cz + cx)` or `pB + 32768 (n cz + cy)`) plus a
  constant offset, so each `mma` product is row `RA + r` of the CTA's A tile against row
  `RB + c + 8 bo` of its B tile, as before.
- `GemmOutTabG`, `GemmCoverG`: each output address is the polynomial
  `pC + 2 (64n (64 m cz + 64 cx + r) + 64 cy + c)` for its tile row `r` and column `c`, and the 2048 writes
  per CTA cover the tile's 2048 cells (each part about 40 s and 7.7 GB).
- `GemmOutG`: `out_val`, `cover` and `gemm_correct`. The proof picks the CTA at
  `(R/64, Cc/64, b)` for the cell, takes the write that `cover` gives, and reads the final cell through `gemm_grid`.

### Within a float tolerance (2026-12-25)

`Sol.Tc.GemmErrG.gemm_tol`: for every launch in `LaunchG` (batches included), every output write of
every thread of every CTA, taken as the hardware computes it, is within a stated tolerance of the
exact elements of C. Standard axioms only.

The hardware's value is TensorLean's own (`SymTerm.hwVal`, its error analysis): the written term
evaluated with each float node rounded as its instruction says. Three kinds of node occur:

- **`mma.sync` (bf16 elements, a zero f32 accumulator):** `MmaBf16 U`, either MMA-Sim's fused
  dot-add (`Unspecified.TensorCoreModel`, arXiv:2511.10909, Table III: products exact, every term
  truncated toward zero 25 bits below the largest exponent, the sum truncated to f32) or the sm_120
  rule (`Unspecified.Sm120Model`, `Sol.Tc.MmaSm120`): the same with the alignment exponent at least
  -133, so no term is cut finer than `2^-158`. The PTX ISA leaves this open, so it is an assumption
  about the GPU. MMA-Sim checked its model on Hopper and datacenter Blackwell. On an RTX 5060 Ti
  (`sm_120a`) the sm_120 rule matches all 503,808 outputs of 3,936 `mma.sync` calls bit for bit, and
  MMA-Sim's matches all but 203 near-underflow ones (`verification/gpu-checks/mma_model`). Error per
  element under either (`mma_err`, from the fork's `abs_fusedDotAdd_sub_le` and its sm_120 copy
  `abs_fusedDotAddFloor_sub_le`): `rhoM · Σ|a·b| + tauM`, with
  `rhoM = 17·2^-25·(1+2^-23) + 2^-23 ≈ 6.3·10^-7`.
- **`add.f32`, to nearest:** each output column is a tree of 16 adds over its 16 `mma` products, one
  per k-chunk (height and node count checked). `tree_hw`: within `(1+u)^16` of the leaves' errors,
  `(1+u)^16 - 1` of their magnitudes and one `2^-150` per node, `u = 2^-24`.
- **`cvt.rn.bf16.f32`:** within `2^-8 |x| + 2^-134` (`hw_cvt` with the fork's `abs_hwFit_sub_le`).

The values pass through shared memory between the adds and the convert, so the valuation `envH`
gives each epilogue load element the hardware's value of the stored tree it reads, as TensorLean
does for values that pass through memory.

The bound: with `S = Σ_k |A[R][k] · B[Cc][k]|` and `C = CvalG R Cc`,

`|h - C| ≤ tolT = 2^-8 (|C| + E) + 2^-134 + E`, `E = (1+u)^16 (rhoM S + 16 tauM) + ((1+u)^16 - 1) S + 16 (1+u)^16 2^-150`,

about `2^-8 |C| + 1.6·10^-6 · S`. The bf16 output's half ulp dominates; the f32 part is the
`mma` truncation (`6.3·10^-7 S`) and the 16 adds (`9.5·10^-7 S`). Hypothesis: every element of A and
B at most `amax ≤ 2^40` in magnitude, which keeps every partial sum far from f32's range.

Modules: `MmaSm120` (the sm_120 rule and its error), `GemmErrBase` (the three kinds of node, the
add-tree induction, the constants' sizes) and `GemmErrG` (the hardware valuation, checks on the
epilogue's terms, `leaf_hw`, `cell_hw`, `hw_half`, `gemm_tol`). No fork-core file was changed.

### Partial edge tiles (2026-12-28)

`GemmOutE.gemm_correctE` extends `gemm_correct` to any `M` and any `N` that is a multiple of 8,
`K = 256`, batches included. The launch (`GemmLaunchE.LaunchE`) is a grid of `⌈M/64⌉ × ⌈N/64⌉ × l`
CTAs, each side at most 128, with A row-major `M × 256` per batch, B row-major `N × 256` per batch
and C row-major `M × N` per batch. Once every thread of every CTA has finished, batch `b`'s C cell
at row `R < M`, columns `Cc`, `Cc + 1 < N` (even `Cc`) holds the bf16 pair of the exact sums of row
`R` of A against rows `Cc` and `Cc + 1` of B (`CvalE`). The hypotheses on global memory are those of
`gemm_correct`, with A's rows below `M · l` and B's below `N · l`.

`GemmErrE.gemm_tolE` is the float tolerance for the same launches: every output write that runs,
taken as the hardware computes it, sits at C's cell of a row below `M` and columns below `N`, and
holds bf16 values within `tolT` of the exact elements (the bound of `gemm_tol`, with `SE` the sum of
the products' magnitudes). Both theorems use only `propext`, `Classical.choice` and `Quot.sound`.

How the proof differs from the full-tile one:

* **Copies past the matrix.** A `cp.async` whose row is at or past `M` (or `N`) has source size 0: it
  reads nothing and fills its 16 shared bytes with zeros (`GemmAddrE.szN`, `GemmReadE`). The
  copies' read footprint holds only rows inside the matrix (`GemmFootE`, `GemmInstrE.R_env`), so
  `hMb` asks for finite bf16 values only there. An `mma` reads those zeros as bf16 zeros, so each
  product is a masked sum: `Aval` and `Bval` are 0 past the matrix (`GemmFragE.prod_eq`).
* **One trace per thread.** The kernel tests each of its four 16-byte store groups against `M` and
  `N`. The trace is shared up to the first test (step 3199, `GemmBridgeE`: up to there it equals the
  full-tile trace, so the full-tile table checks are reused) and then splits into 16 tails, one for
  each set of taken branches (`GemmTraceVE`). A thread follows the tail its
  own tests choose (`GemmGuardE.mvOf`).
* **The stores.** Choice 0's tail takes all four branches; its 16 writes come in four blocks
  (`GemmGridE.wb`), and every tail writes only the blocks it takes (`GemmGridE.write_in`). Each write's
  address is C's cell of its row and column, and its branch test compares that row with `M` and
  that column's 8-aligned start with `N` (`GemmOutTabE.wOK`, checked for all 128 threads in
  the kernel checks). Each choice records the blocks it takes at fixed tail steps
  (`GemmCoverE.posT`, `posOKE`), and the 2048 write cells cover the 64 × 64 tile (`coverOKE`). So a
  cell inside the matrix is written, by the one thread whose test passes, and a cell outside it is
  never written.

## What is left for the full GEMM proof, and its size

1. **The CTA obligation**: done (`gemmCtaFull`, above).
2. **The grid level**: done for the one launch (`gemm_grid`, above).
3. **The functional statement**: done (`gemm_correct`, above).
4. **Other launches**: done for every grid of full 64×64 tiles up to 128 × 128 × 128 CTAs with
   `K = 256`, batches included (`GemmOutG.gemm_correct`, above), and for partial edge tiles: any
   `M`, any `N` a multiple of 8 (`GemmOutE.gemm_correctE`, `GemmErrE.gemm_tolE`, above). Not
   covered: other `K`, `N` not a multiple of 8, other batch strides, and other block shapes. Other `K` needs a looped trace (one
   checked loop body reused for each iteration, with a proof that the checker treats iterations
   alike) in place of the unrolled 3,277-step trace: about 2 to 3 times the general-launch work.
   Attention adds `ldmatrix.trans`,
online softmax and a second mma chain, and reuses the framework above.

## Rebuild

As in `VERIFICATION.md` (TensorLean at 6d255d5, `tensorlean-divsafe.patch`, `tensorlean-fork.patch`,
Lean 4.34.1), then `tensorlean-async-reads.patch`, `tensorlean-cta-shared.patch` and
`tensorlean-ldv-shared.patch` in that order (for `SymTc` and the modules after it; PR 37's
`tensorlean-fork.patch` at 1ea1404 already holds all three, so with it they are not applied again), then from `sol/`:
`lake build Sol.Tc.KStep Sol.Tc.CtaTc Sol.Tc.GemmRun`. Build `Sol.Tc.GemmTr00` … `Sol.Tc.GemmTr16` one at a time
(each 9 to 90 s and up to about 9 GB), then `Sol.Tc.GemmTrace` and `Sol.Tc.CtaTr`. `Sol.Tc.TcCalib` fails by design. For the general launches build, for each K, `Sol.TcK<K>.GemmLit` and
`GemmLitE` (4 to 10 minutes each, 5 to 6 GB), the trace stretches `GemmTr00` … and `GemmTrE00` … (about
2 minutes and 7 GB each: a stretch of 200 steps is checked 50 steps at a time, see `Tc/GemmStretch`), then `GemmChk` and
`GemmChkE` (18 and 43 minutes at K = 192, 50 and 62 at K = 512, up to 14 GB: one at a time, on a machine with 16 GB), then `GemmMain`. The shared proofs
(`Sol.Tc.GemmErrE` and what it imports) take about 5 minutes in all and need none of these.
To regenerate: `lake env lean Sol/Tc/BlockProbe.lean > items.txt`,
then `gen/gen_tc_block.py items.txt Sol/Tc/GemmBlock.lean`.

## One text for every K

The four results (`gemm_correct` and `gemm_tol` for full tiles, `gemm_correctE` and `gemm_tolE` for edge tiles) hold at
K = 192, 256 and 512, on `propext`, `Classical.choice` and `Quot.sound` only. The PTX body is the same for every K; K
reaches the proof through the launch parameter and the trace, and every count and place in the trace is linear in
`nT = K / 64`: `578 nT + 964` steps for a full launch, `578 nT + 887` for the edge tiles' shared trace, `nT + 4`
barriers, `nT + 2` commits, `8 nT` copies, `16 nT + 4` `ldmatrix`. Each output is an add tree of `4 nT` k-chunk
products. So the proofs are written once:

- `Tc/GemmRunG`: the class `GK`, what the proofs are given for one K: `nT`, K, and tables recorded from one run.
- `Tc/GemmDefsG`: what the kernel checks, as definitions. `Tc/GemmChecksG`: the class `Checks`, the list of the 58
  checked facts. The other `Tc/Gemm*G` prove everything from `[GK] [Checks]` and contain no trace check, so a change
  in a proof re-runs none.
- `Tc/GemmRunE`, `GemmDefsE`, `GemmChecksE`, `Gemm*E`: the same for edge tiles, with `GKE` and `ChecksE`.
- `Tc/GemmFull`: full tiles from edge tiles. A launch of full tiles is a launch with `M = 64 m` and `N = 64 n`, so
  `gemm_correct_all` is `gemm_correctE_all` at those sizes. `gemm_tol` keeps its own proof, because its statement is
  about the writes `W_all` of the full-tile trace. `GemmGridG.gemm_grid` ties those writes to a run: after it, each
  write's cell holds the value the write records, and every other cell is as it was. It has the statement it had, and is
  derived too: the two traces write the same cells (`out_val`, `cover`) and read the same ones (`srcN_full`). The
  full-tile versions of the steps under it (`gemmCtaFull` and the thread, warp and CTA files) are gone.
- `Tc/GemmRecG`, `GemmRecE`: how each table is recorded. `Tc/GemmKernelG`, `GemmKernelE`: the checks as tactics,
  and the checks about every place of the trace are evaluated together, 200 places at a time.
  The four storing steps are replayed once and their writes written out (`eval_some`), and two checks read those.
- `TcK192/`, `TcK256/`, `TcK512/`: the tables (`GemmLit`, `GemmLitE`), the trace stretches (`GemmTr*`, `GemmTrE*`), the
  checks (`GemmChk`, `GemmChkE`) and the four theorems with this K's numbers (`GemmMain`). The names are
  `Sol.TcK192.GemmOutG.gemm_correct` and so on; those of K = 256 are `Sol.Tc.GemmOutG.gemm_correct` and so on.

`tools/newk.py K` writes such a folder. K = 320, 384 and 448 were not built. K = 64 and K = 128 are not covered: the
loop's last fragment prefetch reads a shared stage that no copy wrote. The value is dead, but the ldmatrix table in
this proof needs a copy for every row it reads.

At K = 512 the error bound uses `(1 + u32) ^ 32` and 32 roundings, for add trees of 32 leaves; the shared proof bounds
the tile's magnitude sum by `2 ^ 89` at every K.
