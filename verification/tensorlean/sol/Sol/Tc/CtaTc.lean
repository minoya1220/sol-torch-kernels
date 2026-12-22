import Sol.Tc.WarpBar
import Sol.Tc.CpAsync

/-! # The CTA obligation for kernels with tensor-core collectives (`CTAAuxSound.ofTc`)

A `GridSoundVal.CTAAuxSound` for kernels whose threads each have a `SymStmtT` derivation and whose
warp collectives are `ldmatrix.x4` (no `.trans`), `mma.sync.m16n8k16` (bf16, f32 accumulators) and
`bar.sync`, inside loops or not, and whose only operations in flight are `cp.async` copies. This
file proves the warp steps (`warp_sound_ldm`, `warp_sound_mma`, `warp_sound_bar`) and the copy
completions; the kernel supplies one invariant `P` and its upkeep.

`P` is over the CTA's threads and its CTA-local state together (`tensorlean-cta-shared.patch`): it
must say which instructions the lanes stand at (`hcoll`) and that a site names one instruction
(`huniq`), and it holds whatever else the kernel's proof needs, such as that the lanes of a warp
are in the same iteration where they meet at a collective (which the valuation's occurrence keys
rely on), and what each shared stage holds given where the warps stand relative to the barriers
and waits. At each warp step at `ldmatrix` or `mma.sync`, the kernel shows the data the step
reads, and that the valuation's result items read as what the step computes (`hldm`, `hmma`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Sol.Tc.SymTc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.WarpBfly (laneState_waiting)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The warp collectives this instance covers. -/
def TcCollOK : Instr → Prop
  | .ldmatrix tr ds _ => tr = false ∧ ds.length = 4
  | .mmaSync sp ty d _ _ _ f => sp = .m16n8k16 ∧ ty = .bf16 ∧ f = false ∧ d.length = 4
  | .bar sy _ _ => sy = true
  | _ => False

theorem tcCollOK_cases {i : Instr} (h : TcCollOK i) :
    (∃ ds a, i = .ldmatrix false ds a ∧ ds.length = 4) ∨
    (∃ d a b c, i = .mmaSync .m16n8k16 .bf16 d a b c false ∧ d.length = 4) ∨
    (∃ a b, i = .bar true a b) := by
  cases i <;> simp only [TcCollOK] at h <;>
    first
    | (obtain ⟨rfl, h'⟩ := h; exact .inl ⟨_, _, rfl, h'⟩)
    | (obtain ⟨rfl, rfl, rfl, h'⟩ := h; exact .inr (.inl ⟨_, _, _, _, rfl, h'⟩))
    | (subst h; exact .inr (.inr ⟨_, _, rfl⟩))

theorem pairAt_false_of_ok {ws : List (Nat × Waiting 𝕜)} {q : Nat × Waiting 𝕜} {ws' : List (Nat × Waiting 𝕜)}
    (hws : ws = q :: ws') (h : TcCollOK q.2.instr) : pairAt ws = false := by
  subst hws
  simp only [pairAt, List.head?_cons]
  rcases tcCollOK_cases h with ⟨_, _, he, _⟩ | ⟨_, _, _, _, he, _⟩ | ⟨_, _, he⟩ <;> rw [he]

variable {n : Nat} {L : Launch 𝕜} {envV : Fin n → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Fin n → Nat → Width → Prop} {W_all : Fin n → List SymGlobalWrite} {body : Stmt}
  {K : Nat → Option Nat} {r_init r_final : Fin n → SymRegs} {e : Fin n → Bool}

/-- Every operation in flight is a `cp.async` copy. -/
def CopiesOnly (loc : CTALocal 𝕜) : Prop :=
  ∀ op ∈ loc.inflight, ∃ src dst size m t g, op = .asyncCopy src dst size m t g

theorem setRegs_nil {n : Nat} (s : SCTAConfig 𝕜 n) : s.setRegs [] = s.threads := by
  funext i; rfl

/-- The CTA-local state after copy `j` (`.asyncCopy src dst size m t g`) completes. -/
abbrev afterCopy (sh : CTAShared 𝕜) (j src dst size m : Nat) : CTAShared 𝕜 :=
  { sh with inflight := sh.inflight.eraseIdx j,
            shared := (sh.shared.copy dst sh.global src m).zero (dst + m) (size - m) }

/-- `CTAAuxSound` for a kernel with tensor-core collectives; see the module docstring. -/
def CTAAuxSound.ofTc
    (hinit : ∀ (i : Fin n) (rf : RegFile 𝕜),
      (r_init i).DescribesVal (envV i) M₀ rf ∧
      (r_init i).BaseReadsVal (envV i) M₀
        { pc := 0, regs := rf, status := .running, sharedBase := L.sharedBase i.val })
    (hbody : ∀ i : Fin n, SymStmtT L i.val (envV i) M₀ (R_env i) K (r_init i) body (r_final i) (W_all i) (e i))
    (hn : n % 32 = 0)
    (P : (Fin n → SThread 𝕜) → CTALocal 𝕜 → Prop)
    (hcoll : ∀ ths loc, P ths loc → ∀ i g k, (ths i).cont = .instr g :: k → g.instr.collective?.isSome = true →
      TcCollOK g.instr)
    (huniq : ∀ ths loc, P ths loc → ∀ i j : Fin n, i.val / 32 = j.val / 32 → ∀ g k g' k',
      (ths i).cont = .instr g :: k → (ths j).cont = .instr g' :: k' → g.site = g'.site → g = g')
    (hldm : ∀ (s : SCTAConfig 𝕜 n) (σ : ∀ i : Fin n, ((hbody i).toThreadSim (hinit i)).State)
      (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ht0 : t₀ < n) (g0 : GInstr) (k0 : List Stmt)
      (ds : List (Reg B32)) (a : Address B32),
      (∀ i, ((hbody i).toThreadSim (hinit i)).inv (σ i) (s.threads i)) → P s.threads s.sh.toCTALocal →
      group s.laneState t₀ = .ok (some ws) →
      (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0 → g0.instr = .ldmatrix false ds a →
      ∃ (q p : Nat → Nat) (V : Nat → Nat → Val 𝕜),
        (∀ t : Fin n, t.val / 32 = t₀ / 32 → (s.threads t).th.addr? a = some (q (t.val % 32))) ∧
        (∀ j, j < 32 → L.sharedCell (t₀ / 32 * 32 + j) false (q j) = some (p j)) ∧
        (∀ j, j < 32 → p j % 16 = 0) ∧
        (∀ j, j < 32 → s.sh.mbarIn (p j) 16 = false) ∧
        (∀ j, j < 32 → ∀ c, c < 8 → s.sh.shared.load (p j + 2 * c) .w16 = some (V j c)) ∧
        (∀ i : Fin n, i.val / 32 = t₀ / 32 → ∀ m, OccIs (envV i) M₀ K g0.site (σ i).1 m →
          ∀ j v, ((List.range 4).map (ldx4Val V (i.val % 32)))[j]? = some v →
          ∀ u, envV i (tcVar g0.site 4 j m) = some u → Val.Agree .w32 u v ∧ u.IntFits .w32))
    (hmma : ∀ (s : SCTAConfig 𝕜 n) (σ : ∀ i : Fin n, ((hbody i).toThreadSim (hinit i)).State)
      (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ht0 : t₀ < n) (g0 : GInstr) (k0 : List Stmt)
      (d a b c : List (Reg B32)),
      (∀ i, ((hbody i).toThreadSim (hinit i)).inv (σ i) (s.threads i)) → P s.threads s.sh.toCTALocal →
      group s.laneState t₀ = .ok (some ws) →
      (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0 → g0.instr = .mmaSync .m16n8k16 .bf16 d a b c false →
      ∃ (xa xb xc : Nat → Nat → 𝕜),
        (∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ i, i < 8 → (a[i / 2]?).bind
          (fun r => Tc.elemOfCell .bf16 (decide (i % 2 = 1)) ((s.threads t).th.regs.get r)) =
            some (xa (t.val % 32) i : ExtReal 𝕜)) ∧
        (∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ i, i < 4 → (b[i / 2]?).bind
          (fun r => Tc.elemOfCell .bf16 (decide (i % 2 = 1)) ((s.threads t).th.regs.get r)) =
            some (xb (t.val % 32) i : ExtReal 𝕜)) ∧
        (∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ i, i < 4 → (c[i]?).bind
          (fun r => FP.ofVal .fp32 ((s.threads t).th.regs.get r)) = some (xc (t.val % 32) i : ExtReal 𝕜)) ∧
        (∀ i : Fin n, i.val / 32 = t₀ / 32 → ∀ m, OccIs (envV i) M₀ K g0.site (σ i).1 m →
          ∀ j v, ((List.range 4).map fun k =>
            (Val.num .fp32 (↑(mmaAcc xa xb xc (i.val % 32) k) : ExtReal 𝕜) : Val 𝕜))[j]? = some v →
          ∀ u, envV i (tcVar g0.site 6 j m) = some u → Val.Agree .w32 u v ∧ u.IntFits .w32))
    (hthread_copies : ∀ (s : SCTAConfig 𝕜 n) (i : Fin n) (σ : ((hbody i).toThreadSim (hinit i)).State)
      (t' : SThread 𝕜) (sh' : CTAShared 𝕜),
      ((hbody i).toThreadSim (hinit i)).inv σ (s.threads i) →
      CopiesOnly s.sh.toCTALocal → s.step? L i = some (.next t' sh') → CopiesOnly sh'.toCTALocal)
    (hthread_sh : ∀ (s : SCTAConfig 𝕜 n) (σ : ∀ i : Fin n, ((hbody i).toThreadSim (hinit i)).State) (i : Fin n),
      (∀ j, ((hbody j).toThreadSim (hinit j)).inv (σ j) (s.threads j)) → P s.threads s.sh.toCTALocal →
      (s.threads i).th.status = .running →
      ∀ gi k, (s.threads i).cont = .instr gi :: k → ShLoadAt L i.val (envV i) gi (s.threads i).th s.sh)
    (hinit_cta : ∀ ths : Fin n → SThread 𝕜, (∀ i, (ths i).cont = [body] ∧ (ths i).th.status = .running) →
      P ths { shared := Mem.empty, mbar := fun _ => none })
    (hthread_cta : ∀ (s : SCTAConfig 𝕜 n) (i : Fin n) (σ : ((hbody i).toThreadSim (hinit i)).State)
      (t' : SThread 𝕜) (sh' : CTAShared 𝕜),
      ((hbody i).toThreadSim (hinit i)).inv σ (s.threads i) → P s.threads s.sh.toCTALocal →
      CopiesOnly s.sh.toCTALocal →
      s.step? L i = some (.next t' sh') → P (upd s.threads i t') sh'.toCTALocal)
    (hbar_cta : ∀ (s : SCTAConfig 𝕜 n) (key : Nat × BarId),
      P s.threads s.sh.toCTALocal → s.barDone L key →
      P (s.releaseBar L key).threads (s.releaseBar L key).sh.toCTALocal)
    (hcluster_cta : ∀ (s : SCTAConfig 𝕜 n),
      P s.threads s.sh.toCTALocal → s.clusterDone → P s.threads s.releaseCluster.sh.toCTALocal)
    (hcopy_cta : ∀ (s : SCTAConfig 𝕜 n) (σ : ∀ i : Fin n, ((hbody i).toThreadSim (hinit i)).State)
      (j src dst size m t : Nat) (g : Option Nat),
      (∀ i, ((hbody i).toThreadSim (hinit i)).inv (σ i) (s.threads i)) → P s.threads s.sh.toCTALocal →
      (∀ i a_r w_r, R_env i a_r w_r → s.sh.global.load a_r w_r = M₀.load a_r w_r) →
      s.sh.inflight[j]? = some (.asyncCopy src dst size m t g) → (AsyncOp.asyncCopy src dst size m t g).ready s.sh.inflight →
      P s.threads (afterCopy s.sh j src dst size m).toCTALocal)
    (hwarp_cta : ∀ (s : SCTAConfig 𝕜 n) (σ : ∀ i : Fin n, ((hbody i).toThreadSim (hinit i)).State)
      (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ths : List (Nat × Thread 𝕜)) (sh' : CTAShared 𝕜),
      (∀ i, ((hbody i).toThreadSim (hinit i)).inv (σ i) (s.threads i)) → P s.threads s.sh.toCTALocal →
      group s.laneState t₀ = .ok (some ws) → s.early L ws = false → execWarp L ws s.sh = .ok (ths, sh') →
      sh'.shared = s.sh.shared → sh'.inflight = s.sh.inflight →
      P (fun i => match ths.lookup i.val with
        | some th => { th := th, cont := (s.threads i).cont.tail }
        | none => s.threads i) sh'.toCTALocal) :
    CTAAuxSound L envV M₀ R_env W_all body (fun i => (hbody i).toThreadSim (hinit i)) where
  localInv := CopiesOnly
  init_local := fun op hop => by simp at hop
  ctaInv ths loc := P ths loc ∧ CopiesOnly loc
  thread_local := fun s i σ t' sh' hinv _ hloc hstep => hthread_copies s i σ t' sh' hinv hloc hstep
  thread_sh := fun s σ i hinv hcta _ hrun gi k hc => hthread_sh s σ i hinv hcta.1 hrun gi k hc
  bar_local := fun _ _ hloc _ => hloc
  cluster_local := fun _ hloc _ => hloc
  warp_sound := fun s σ t₀ ws ths sh' hloc hinv hcta hgrp hearly hexec => by
    have hw0 : ∃ w₀, s.laneState t₀ = .waiting w₀ := by
      cases hl : s.laneState t₀ with
      | waiting w => exact ⟨w, rfl⟩
      | _ => rw [group_of_not_waiting _ _ (by intro w hw; rw [hl] at hw; cases hw)] at hgrp; cases hgrp
    obtain ⟨w₀, hl0⟩ := hw0
    obtain ⟨ht0, g0, k0, hc0, _, hcol0, _⟩ := laneState_waiting hl0
    have hok := hcoll s.threads _ hcta.1 ⟨t₀, ht0⟩ g0 k0 hc0 hcol0
    have hn' : t₀ / 32 * 32 + 32 ≤ n := by omega
    have huq : ∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
        g.site = g0.site → g = g0 :=
      fun t htw g k hc hs => huniq s.threads _ hcta.1 t ⟨t₀, ht0⟩ htw g k g0 k0 hc hc0 hs
    have key : (sh'.global = s.sh.global ∧ sh'.shared = s.sh.shared ∧ sh'.inflight = s.sh.inflight) ∧
        ∃ σ' : ∀ i : Fin n, ((hbody i).toThreadSim (hinit i)).State,
          (∀ i, ((hbody i).toThreadSim (hinit i)).inv (σ' i) (match ths.lookup i.val with
            | some th => { th := th, cont := (s.threads i).cont.tail }
            | none => s.threads i)) ∧
          (∀ i sw, ((hbody i).toThreadSim (hinit i)).execd (σ' i) sw ↔
            ((hbody i).toThreadSim (hinit i)).execd (σ i) sw) := by
      rcases tcCollOK_cases hok with ⟨ds, a, hg, hlen⟩ | ⟨d, a, b, c, hg, hlen⟩ | ⟨a, b, hg⟩
      · obtain ⟨q, p, V, hq, hp, hal, hmb, hv, henv⟩ := hldm s σ t₀ ws ht0 g0 k0 ds a hinv hcta.1 hgrp hc0 hg
        obtain ⟨hsh, hσ⟩ := warp_sound_ldm hinit hbody hinv hn' hgrp hexec ht0 hc0 hg hlen huq q p V hq hp hal
          hmb hv henv
        subst hsh
        exact ⟨⟨rfl, rfl, rfl⟩, hσ⟩
      · obtain ⟨xa, xb, xc, hA, hB, hC, henv⟩ := hmma s σ t₀ ws ht0 g0 k0 d a b c hinv hcta.1 hgrp hc0 hg
        obtain ⟨hsh, hσ⟩ := warp_sound_mma hinit hbody hinv hn' hgrp hexec ht0 hc0 hg hlen huq xa xb xc
          hA hB hC henv
        subst hsh
        exact ⟨⟨rfl, rfl, rfl⟩, hσ⟩
      · obtain ⟨hglob, hshd, hinf, hσ⟩ := warp_sound_bar hinit hbody hinv hgrp hexec ht0 hc0 hg huq
        exact ⟨⟨hglob, hshd, hinf⟩, hσ⟩
    obtain ⟨⟨hglob, _, hinf⟩, hσ⟩ := key
    refine ⟨hglob, fun op hop => hloc op ?_, hσ⟩
    show op ∈ s.sh.inflight
    rw [← hinf]; exact hop
  pair_sound := fun s σ t₀ ws sh' _ _ hcta hgrp hpair => by
    exfalso
    have hw0 : ∃ w₀, s.laneState t₀ = .waiting w₀ := by
      cases hl : s.laneState t₀ with
      | waiting w => exact ⟨w, rfl⟩
      | _ => rw [group_of_not_waiting _ _ (by intro w hw; rw [hl] at hw; cases hw)] at hgrp; cases hgrp
    cases hws : ws with
    | nil => rw [hws] at hpair; simp [PtxSem.Semantics.pairEarly] at hpair
    | cons q ws' =>
      have hq := PtxSem.Symbolic.Reconstruct.FootprintCert.group_mem_waiting hgrp q (by rw [hws]; exact List.mem_cons_self)
      obtain ⟨htq, gq, kq, hcq, _, hcolq, hwq⟩ := laneState_waiting hq
      have hokq := hcoll s.threads _ hcta.1 ⟨q.1, htq⟩ gq kq hcq hcolq
      have hpa : pairAt ws = false := pairAt_false_of_ok hws (by rw [hwq]; exact hokq)
      rw [hws] at hpair hpa
      simp [PtxSem.Semantics.pairEarly, hpa] at hpair
  async_sound := fun s σ j op rs sh' hloc hinv hreads hin _ hperf => by
    obtain ⟨src, dst, size, m, t, g, rfl⟩ := hloc op (List.mem_of_getElem? hin)
    rw [performAsync_asyncCopy] at hperf
    simp only [Except.ok.injEq, Prod.mk.injEq] at hperf
    obtain ⟨rfl, rfl⟩ := hperf
    refine ⟨rfl, fun op' hop' => hloc op' (List.mem_of_mem_eraseIdx hop'), σ, fun i => ?_, fun _ _ => Iff.rfl⟩
    rw [setRegs_nil]; exact hinv i
  clc_local := fun s j rank targets mc z sh' hloc hin _ => by
    obtain ⟨_, _, _, _, _, _, h⟩ := hloc _ (List.mem_of_getElem? hin); cases h
  init_cta := fun ths h => ⟨hinit_cta ths h, fun op hop => by simp at hop⟩
  thread_cta := fun s i σ t' sh' hinv hcta hstep =>
    ⟨hthread_cta s i σ t' sh' hinv hcta.1 hcta.2 hstep, hthread_copies s i σ t' sh' hinv hcta.2 hstep⟩
  bar_cta := fun s key hcta hbar => ⟨hbar_cta s key hcta.1 hbar, hcta.2⟩
  cluster_cta := fun s hcta hcl => ⟨hcluster_cta s hcta.1 hcl, hcta.2⟩
  async_cta := fun s σ j op rs sh' hloc hinv hcta hreads hin hready hperf => by
    obtain ⟨src, dst, size, m, t, g, rfl⟩ := hloc op (List.mem_of_getElem? hin)
    rw [performAsync_asyncCopy] at hperf
    simp only [Except.ok.injEq, Prod.mk.injEq] at hperf
    obtain ⟨rfl, rfl⟩ := hperf
    rw [setRegs_nil]
    exact ⟨hcopy_cta s σ j src dst size m t g hinv hcta.1 hreads hin hready,
      fun op' hop' => hloc op' (List.mem_of_mem_eraseIdx hop')⟩
  pair_cta := fun s t₀ ws sh' hcta hgrp hpair => by
    exfalso
    have hw0 : ∃ w₀, s.laneState t₀ = .waiting w₀ := by
      cases hl : s.laneState t₀ with
      | waiting w => exact ⟨w, rfl⟩
      | _ => rw [group_of_not_waiting _ _ (by intro w hw; rw [hl] at hw; cases hw)] at hgrp; cases hgrp
    cases hws : ws with
    | nil => rw [hws] at hpair; simp [PtxSem.Semantics.pairEarly] at hpair
    | cons q ws' =>
      have hq := PtxSem.Symbolic.Reconstruct.FootprintCert.group_mem_waiting hgrp q (by rw [hws]; exact List.mem_cons_self)
      obtain ⟨htq, gq, kq, hcq, _, hcolq, hwq⟩ := laneState_waiting hq
      have hokq := hcoll s.threads _ hcta.1 ⟨q.1, htq⟩ gq kq hcq hcolq
      have hpa : pairAt ws = false := pairAt_false_of_ok hws (by rw [hwq]; exact hokq)
      rw [hws] at hpair hpa
      simp [PtxSem.Semantics.pairEarly, hpa] at hpair
  warp_cta := fun s σ t₀ ws ths sh' hinv hcta hgrp hearly hexec => by
    have hw0 : ∃ w₀, s.laneState t₀ = .waiting w₀ := by
      cases hl : s.laneState t₀ with
      | waiting w => exact ⟨w, rfl⟩
      | _ => rw [group_of_not_waiting _ _ (by intro w hw; rw [hl] at hw; cases hw)] at hgrp; cases hgrp
    obtain ⟨w₀, hl0⟩ := hw0
    obtain ⟨ht0, g0, k0, hc0, _, hcol0, _⟩ := laneState_waiting hl0
    have hok := hcoll s.threads _ hcta.1 ⟨t₀, ht0⟩ g0 k0 hc0 hcol0
    have hn' : t₀ / 32 * 32 + 32 ≤ n := by omega
    have huq : ∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
        g.site = g0.site → g = g0 :=
      fun t htw g k hc hs => huniq s.threads _ hcta.1 t ⟨t₀, ht0⟩ htw g k g0 k0 hc hc0 hs
    have key : (sh'.global = s.sh.global ∧ sh'.shared = s.sh.shared ∧ sh'.inflight = s.sh.inflight) ∧
        ∃ σ' : ∀ i : Fin n, ((hbody i).toThreadSim (hinit i)).State,
          (∀ i, ((hbody i).toThreadSim (hinit i)).inv (σ' i) (match ths.lookup i.val with
            | some th => { th := th, cont := (s.threads i).cont.tail }
            | none => s.threads i)) ∧
          (∀ i sw, ((hbody i).toThreadSim (hinit i)).execd (σ' i) sw ↔
            ((hbody i).toThreadSim (hinit i)).execd (σ i) sw) := by
      rcases tcCollOK_cases hok with ⟨ds, a, hg, hlen⟩ | ⟨d, a, b, c, hg, hlen⟩ | ⟨a, b, hg⟩
      · obtain ⟨q, p, V, hq, hp, hal, hmb, hv, henv⟩ := hldm s σ t₀ ws ht0 g0 k0 ds a hinv hcta.1 hgrp hc0 hg
        obtain ⟨hsh, hσ⟩ := warp_sound_ldm hinit hbody hinv hn' hgrp hexec ht0 hc0 hg hlen huq q p V hq hp hal
          hmb hv henv
        subst hsh
        exact ⟨⟨rfl, rfl, rfl⟩, hσ⟩
      · obtain ⟨xa, xb, xc, hA, hB, hC, henv⟩ := hmma s σ t₀ ws ht0 g0 k0 d a b c hinv hcta.1 hgrp hc0 hg
        obtain ⟨hsh, hσ⟩ := warp_sound_mma hinit hbody hinv hn' hgrp hexec ht0 hc0 hg hlen huq xa xb xc
          hA hB hC henv
        subst hsh
        exact ⟨⟨rfl, rfl, rfl⟩, hσ⟩
      · obtain ⟨hglob, hshd, hinf, hσ⟩ := warp_sound_bar hinit hbody hinv hgrp hexec ht0 hc0 hg huq
        exact ⟨⟨hglob, hshd, hinf⟩, hσ⟩
    obtain ⟨⟨_, hshd, hinf⟩, _⟩ := key
    refine ⟨hwarp_cta s σ t₀ ws ths sh' hinv hcta.1 hgrp hearly hexec hshd hinf, fun op hop => hcta.2 op ?_⟩
    show op ∈ s.sh.inflight
    rw [← hinf]; exact hop
  clc_cta := fun s j rank targets mc z sh' hcta hin _ => by
    obtain ⟨_, _, _, _, _, _, h⟩ := hcta.2 _ (List.mem_of_getElem? hin); cases h

end Sol.Tc.SymTc
