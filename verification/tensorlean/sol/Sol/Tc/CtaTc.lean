import Sol.Tc.WarpBar

/-! # The CTA obligation for kernels with tensor-core collectives (`CTAAuxSound.ofTc`)

A `GridSoundVal.CTAAuxSound` for kernels whose threads each have a `SymStmtT` derivation and whose
warp collectives are `ldmatrix.x4` (no `.trans`), `mma.sync.m16n8k16` (bf16, f32 accumulators) and
`bar.sync`, inside loops or not. This file proves the warp steps (`warp_sound_ldm`,
`warp_sound_mma`, `warp_sound_bar`); the kernel supplies two invariants and their upkeep:

* `P`, over the CTA's threads: it must say which instructions the lanes stand at (`hcoll`), that a
  site names one instruction (`huniq`), and whatever else the kernel's proof needs, such as that
  the lanes of a warp are in the same iteration where they meet at a collective (which the
  valuation's occurrence keys rely on) and where each warp stands relative to the barriers;
* `Q`, over the CTA's shared state, depending on its shared memory and its copies in flight only
  (`hQ_congr`): what the shared cells hold, by k-tile, as the pipeline fills and reuses them.

At each warp step at `ldmatrix` or `mma.sync`, the kernel shows the data the step reads, and that
the valuation's result items read as what the step computes (`hldm`, `hmma`). -/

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

/-- `CTAAuxSound` for a kernel with tensor-core collectives; see the module docstring. -/
def CTAAuxSound.ofTc
    (hinit : ∀ (i : Fin n) (rf : RegFile 𝕜),
      (r_init i).DescribesVal (envV i) M₀ rf ∧
      (r_init i).BaseReadsVal (envV i) M₀
        { pc := 0, regs := rf, status := .running, sharedBase := L.sharedBase i.val })
    (hbody : ∀ i : Fin n, SymStmtT L i.val (envV i) M₀ (R_env i) K (r_init i) body (r_final i) (W_all i) (e i))
    (hn : n % 32 = 0)
    (Q : CTALocal 𝕜 → Prop) (hQ0 : Q { shared := Mem.empty, mbar := fun _ => none })
    (hQ_congr : ∀ c c' : CTALocal 𝕜, Q c → c'.shared = c.shared → c'.inflight = c.inflight → Q c')
    (P : (Fin n → SThread 𝕜) → Prop)
    (hcoll : ∀ ths, P ths → ∀ i g k, (ths i).cont = .instr g :: k → g.instr.collective?.isSome = true →
      TcCollOK g.instr)
    (huniq : ∀ ths, P ths → ∀ i j : Fin n, i.val / 32 = j.val / 32 → ∀ g k g' k',
      (ths i).cont = .instr g :: k → (ths j).cont = .instr g' :: k' → g.site = g'.site → g = g')
    (hldm : ∀ (s : SCTAConfig 𝕜 n) (σ : ∀ i : Fin n, ((hbody i).toThreadSim (hinit i)).State)
      (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ht0 : t₀ < n) (g0 : GInstr) (k0 : List Stmt)
      (ds : List (Reg B32)) (a : Address B32),
      (∀ i, ((hbody i).toThreadSim (hinit i)).inv (σ i) (s.threads i)) → P s.threads →
      Q s.sh.toCTALocal → group s.laneState t₀ = .ok (some ws) →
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
      (∀ i, ((hbody i).toThreadSim (hinit i)).inv (σ i) (s.threads i)) → P s.threads →
      Q s.sh.toCTALocal → group s.laneState t₀ = .ok (some ws) →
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
    (hthread_local : ∀ (s : SCTAConfig 𝕜 n) (i : Fin n) (σ : ((hbody i).toThreadSim (hinit i)).State)
      (t' : SThread 𝕜) (sh' : CTAShared 𝕜),
      ((hbody i).toThreadSim (hinit i)).inv σ (s.threads i) → P s.threads →
      Q s.sh.toCTALocal → s.step? L i = some (.next t' sh') → Q sh'.toCTALocal)
    (hthread_sh : ∀ (s : SCTAConfig 𝕜 n) (σ : ∀ i : Fin n, ((hbody i).toThreadSim (hinit i)).State) (i : Fin n),
      (∀ j, ((hbody j).toThreadSim (hinit j)).inv (σ j) (s.threads j)) → P s.threads → Q s.sh.toCTALocal →
      (s.threads i).th.status = .running →
      ∀ gi k, (s.threads i).cont = .instr gi :: k → ShLoadAt L i.val (envV i) gi (s.threads i).th s.sh)
    (hbar_local : ∀ (s : SCTAConfig 𝕜 n) (key : Nat × BarId),
      Q s.sh.toCTALocal → s.barDone L key → Q (s.releaseBar L key).sh.toCTALocal)
    (hcluster_local : ∀ (s : SCTAConfig 𝕜 n),
      Q s.sh.toCTALocal → s.clusterDone → Q s.releaseCluster.sh.toCTALocal)
    (hasync : ∀ (s : SCTAConfig 𝕜 n) (σ : ∀ i : Fin n, ((hbody i).toThreadSim (hinit i)).State)
      (j : Nat) (op : AsyncOp) (rs : List (Nat × RegFile 𝕜)) (sh' : CTAShared 𝕜),
      Q s.sh.toCTALocal →
      (∀ i, ((hbody i).toThreadSim (hinit i)).inv (σ i) (s.threads i)) →
      (∀ i a_r w_r, R_env i a_r w_r → s.sh.global.load a_r w_r = M₀.load a_r w_r) →
      s.sh.inflight[j]? = some op →
      op.ready s.sh.inflight →
      performAsync op s.regs? { s.sh with inflight := s.sh.inflight.eraseIdx j } = .ok (rs, sh') →
      sh'.global = s.sh.global ∧ Q sh'.toCTALocal ∧
        ∃ σ' : ∀ i : Fin n, ((hbody i).toThreadSim (hinit i)).State,
          (∀ i, ((hbody i).toThreadSim (hinit i)).inv (σ' i) (s.setRegs rs i)) ∧
          (∀ i sw, ((hbody i).toThreadSim (hinit i)).execd (σ' i) sw ↔
            ((hbody i).toThreadSim (hinit i)).execd (σ i) sw))
    (hclc : ∀ (s : SCTAConfig 𝕜 n) (j rank : Nat) (targets : List (Addr × Addr))
      (multicast : Bool) (z : Nat) (sh' : CTAShared 𝕜),
      Q s.sh.toCTALocal →
      s.sh.inflight[j]? = some (.clcCancel rank targets multicast) →
      performClc z targets { s.sh with inflight := s.sh.inflight.eraseIdx j } = .ok sh' →
      Q sh'.toCTALocal)
    (hinit_cta : ∀ ths : Fin n → SThread 𝕜, (∀ i, (ths i).cont = [body] ∧ (ths i).th.status = .running) → P ths)
    (hthread_cta : ∀ (s : SCTAConfig 𝕜 n) (i : Fin n) (σ : ((hbody i).toThreadSim (hinit i)).State)
      (t' : SThread 𝕜) (sh' : CTAShared 𝕜),
      ((hbody i).toThreadSim (hinit i)).inv σ (s.threads i) → P s.threads →
      s.step? L i = some (.next t' sh') → P (upd s.threads i t'))
    (hbar_cta : ∀ (s : SCTAConfig 𝕜 n) (key : Nat × BarId),
      P s.threads → s.barDone L key → P (s.releaseBar L key).threads)
    (hasync_cta : ∀ (s : SCTAConfig 𝕜 n) (rs : List (Nat × RegFile 𝕜)), P s.threads → P (s.setRegs rs))
    (hwarp_cta : ∀ (s : SCTAConfig 𝕜 n) (σ : ∀ i : Fin n, ((hbody i).toThreadSim (hinit i)).State)
      (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ths : List (Nat × Thread 𝕜)) (sh' : CTAShared 𝕜),
      (∀ i, ((hbody i).toThreadSim (hinit i)).inv (σ i) (s.threads i)) → P s.threads →
      group s.laneState t₀ = .ok (some ws) → s.early L ws = false → execWarp L ws s.sh = .ok (ths, sh') →
      P (fun i => match ths.lookup i.val with
        | some th => { th := th, cont := (s.threads i).cont.tail }
        | none => s.threads i)) :
    CTAAuxSound L envV M₀ R_env W_all body (fun i => (hbody i).toThreadSim (hinit i)) where
  localInv := Q
  init_local := hQ0
  ctaInv := P
  thread_local := hthread_local
  thread_sh := hthread_sh
  bar_local := hbar_local
  cluster_local := hcluster_local
  warp_sound := fun s σ t₀ ws ths sh' hloc hinv hcta hgrp _ hexec => by
    have hw0 : ∃ w₀, s.laneState t₀ = .waiting w₀ := by
      cases hl : s.laneState t₀ with
      | waiting w => exact ⟨w, rfl⟩
      | _ => rw [group_of_not_waiting _ _ (by intro w hw; rw [hl] at hw; cases hw)] at hgrp; cases hgrp
    obtain ⟨w₀, hl0⟩ := hw0
    obtain ⟨ht0, g0, k0, hc0, _, hcol0, _⟩ := laneState_waiting hl0
    have hok := hcoll s.threads hcta ⟨t₀, ht0⟩ g0 k0 hc0 hcol0
    have hn' : t₀ / 32 * 32 + 32 ≤ n := by omega
    have huq : ∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
        g.site = g0.site → g = g0 :=
      fun t htw g k hc hs => huniq s.threads hcta t ⟨t₀, ht0⟩ htw g k g0 k0 hc hc0 hs
    rcases tcCollOK_cases hok with ⟨ds, a, hg, hlen⟩ | ⟨d, a, b, c, hg, hlen⟩ | ⟨a, b, hg⟩
    · obtain ⟨q, p, V, hq, hp, hal, hmb, hv, henv⟩ := hldm s σ t₀ ws ht0 g0 k0 ds a hinv hcta hloc hgrp hc0 hg
      obtain ⟨hsh, hσ⟩ := warp_sound_ldm hinit hbody hinv hn' hgrp hexec ht0 hc0 hg hlen huq q p V hq hp hal hmb
        hv henv
      subst hsh
      exact ⟨rfl, hloc, hσ⟩
    · obtain ⟨xa, xb, xc, hA, hB, hC, henv⟩ := hmma s σ t₀ ws ht0 g0 k0 d a b c hinv hcta hloc hgrp hc0 hg
      obtain ⟨hsh, hσ⟩ := warp_sound_mma hinit hbody hinv hn' hgrp hexec ht0 hc0 hg hlen huq xa xb xc
        hA hB hC henv
      subst hsh
      exact ⟨rfl, hloc, hσ⟩
    · obtain ⟨hglob, hshd, hinf, hσ⟩ := warp_sound_bar hinit hbody hinv hgrp hexec ht0 hc0 hg huq
      exact ⟨hglob, hQ_congr _ _ hloc hshd hinf, hσ⟩
  pair_sound := fun s σ t₀ ws sh' _ _ hcta hgrp hpair => by
    exfalso
    have hw0 : ∃ w₀, s.laneState t₀ = .waiting w₀ := by
      cases hl : s.laneState t₀ with
      | waiting w => exact ⟨w, rfl⟩
      | _ => rw [group_of_not_waiting _ _ (by intro w hw; rw [hl] at hw; cases hw)] at hgrp; cases hgrp
    obtain ⟨w₀, hl0⟩ := hw0
    cases hws : ws with
    | nil => rw [hws] at hpair; simp [PtxSem.Semantics.pairEarly] at hpair
    | cons q ws' =>
      have hq := PtxSem.Symbolic.Reconstruct.FootprintCert.group_mem_waiting hgrp q (by rw [hws]; exact List.mem_cons_self)
      obtain ⟨htq, gq, kq, hcq, _, hcolq, hwq⟩ := laneState_waiting hq
      have hokq := hcoll s.threads hcta ⟨q.1, htq⟩ gq kq hcq hcolq
      have hpa : pairAt ws = false := pairAt_false_of_ok hws (by rw [hwq]; exact hokq)
      rw [hws] at hpair hpa
      simp [PtxSem.Semantics.pairEarly, hpa] at hpair
  async_sound := hasync
  clc_local := hclc
  init_cta := hinit_cta
  thread_cta := hthread_cta
  bar_cta := hbar_cta
  async_cta := hasync_cta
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
      have hokq := hcoll s.threads hcta ⟨q.1, htq⟩ gq kq hcq hcolq
      have hpa : pairAt ws = false := pairAt_false_of_ok hws (by rw [hwq]; exact hokq)
      rw [hws] at hpair hpa
      simp [PtxSem.Semantics.pairEarly, hpa] at hpair
  warp_cta := hwarp_cta

end Sol.Tc.SymTc
