import Sol.Tc.TraceSim
import Sol.Tc.WarpLdm
import Sol.Tc.WarpBar

/-! # Warp steps on the trace simulation

`warp_sound_ldm_trI`, `warp_sound_mma_trI` and `warp_sound_bar_trI` are `warp_sound_ldm`,
`warp_sound_mma` and `warp_sound_bar` with each lane's simulation the trace one (`traceSim`): a
lane at place `k` at the collective is at place `k + 1` after the warp step, its registers as the
trace's next state describes them. The warp-level facts (the group is the whole warp, what the step
computes) are the same lemmas. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Sol.Tc.SymTc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.WarpBfly (laneState_waiting lookup_map_fst perform_bar ebind_ok eif_throw_ok)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

section Tr

variable {n : Nat} {L : Launch 𝕜} {envV : Fin n → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Fin n → Nat → Width → Prop} {K : Nat → Option Nat}
  {iexec : PureRegs → GInstr → Option PureExecResult} {dec : Fin n → SymTerm → Option Bool}
  {S : Fin n → Nat → Option TSt} {body : Stmt} {W_all : Fin n → List SymGlobalWrite}
  (hinit : ∀ (i : Fin n) (rf : RegFile 𝕜),
    (S i 0).isSome ∧ (∀ s, S i 0 = some s → s.cont = [body] ∧ s.exited = false ∧
      s.regs.toSymRegs.DescribesVal (envV i) M₀ rf ∧
      s.regs.toSymRegs.BaseReadsVal (envV i) M₀
        { pc := 0, regs := rf, status := .running, sharedBase := L.sharedBase i.val }))
  (hnext : ∀ (i : Fin n) k s s' r, S i k = some s → tstep iexec (dec i) s = some (s', r) → S i (k + 1) = some s')
  (hend : ∀ (i : Fin n) k s, S i k = some s → tstep iexec (dec i) s = none → s.cont = [] ∨ s.exited = true)
  (hafter : ∀ (i : Fin n) k s, S i k = some s → tstep iexec (dec i) s = none → ∀ k', k < k' → S i k' = none)
  (hexc : ∀ (i : Fin n) k s, S i k = some s → s.exited = true → s.cont = [])
  (hinstr : ∀ (i : Fin n) k s gi rest r, S i k = some s → s.cont = .instr gi :: rest → iexec s.regs gi = some r →
    SymStmtT L i.val (envV i) M₀ (R_env i) K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs r.writes r.mayExit)
  (hdec : ∀ (i : Fin n) g b, dec i g = some b → g.evalVal (envV i) M₀ = some (.int (if b then 1 else 0)))
  (hW : ∀ (i : Fin n) k sw, sw ∈ writesAt iexec (dec i) (S i) k → sw ∈ W_all i)
  (hWc : ∀ (i : Fin n), ∀ sw ∈ W_all i, ∃ k, sw ∈ writesAt iexec (dec i) (S i) k)

/-- Lane `i`'s trace simulation. -/
def trSimI (i : Fin n) : ThreadSim L i.val (envV i) M₀ (R_env i) (W_all i) body :=
  traceSim (hinit i) (hnext i) (hend i) (hafter i) (hexc i) (hinstr i) (hdec i) (hW i) (hWc i)

include hinit hnext hend hafter hexc hinstr hdec hW hWc in
/-- One warp step at an `ldmatrix.x4` (no `.trans`): shared memory is unchanged and, where the
valuation's result items for each lane's occurrence read as the rows the warp addresses, every
lane's thread invariant holds again, one statement further on; lanes of other warps keep theirs. -/
theorem warp_sound_ldm_trI {s : SCTAConfig 𝕜 n} {σ : ∀ i : Fin n, (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).State}
    (hinv : ∀ i, (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv (σ i) (s.threads i))
    {t₀ : Nat} {ws : List (Nat × Waiting 𝕜)} {ths : List (Nat × Thread 𝕜)} {sh' : CTAShared 𝕜}
    (hn : t₀ / 32 * 32 + 32 ≤ n)
    (hgrp : group s.laneState t₀ = .ok (some ws))
    (hexec : execWarp L ws s.sh = .ok (ths, sh'))
    {g0 : GInstr} {k0 : List Stmt} (ht0 : t₀ < n) (hc0 : (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0)
    {ds : List (Reg B32)} {a : Address B32} (hg0 : g0.instr = .ldmatrix false ds a) (hlen : ds.length = 4)
    (huniq : ∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
      g.site = g0.site → g = g0)
    (q p : Nat → Nat) (V : Nat → Nat → Val 𝕜)
    (hq : ∀ t : Fin n, t.val / 32 = t₀ / 32 → (s.threads t).th.addr? a = some (q (t.val % 32)))
    (hp : ∀ j, j < 32 → L.sharedCell (t₀ / 32 * 32 + j) false (q j) = some (p j))
    (hal : ∀ j, j < 32 → p j % 16 = 0)
    (hmb : ∀ j, j < 32 → s.sh.mbarIn (p j) 16 = false)
    (hv : ∀ j, j < 32 → ∀ c, c < 8 → s.sh.shared.load (p j + 2 * c) .w16 = some (V j c))
    (henv : ∀ i : Fin n, i.val / 32 = t₀ / 32 → ∀ s0, S i (σ i).1 = some s0 →
      ∀ m, OccIs (envV i) M₀ K g0.site s0.regs.toSymRegs m →
      ∀ j v, ((List.range 4).map (ldx4Val V (i.val % 32)))[j]? = some v →
      ∀ u, envV i (tcVar g0.site 4 j m) = some u → Val.Agree .w32 u v ∧ u.IntFits .w32) :
    sh' = s.sh ∧
      ∃ σ' : ∀ i : Fin n, (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).State,
        (∀ i, (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv (σ' i) (match ths.lookup i.val with
          | some th => { th := th, cont := (s.threads i).cont.tail }
          | none => s.threads i)) ∧
        (∀ i sw, (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).execd (σ' i) sw ↔
          (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).execd (σ i) sw) ∧
        (∀ i, (σ' i).1 = (σ i).1 + (if i.val / 32 = t₀ / 32 then 1 else 0)) ∧
        (∀ i : Fin n, i.val / 32 = t₀ / 32 → ∃ th, ths.lookup i.val = some th ∧
          th.cpGroups = (s.threads i).th.cpGroups ∧ th.status = (s.threads i).th.status) ∧
        (∀ i : Fin n, i.val / 32 ≠ t₀ / 32 → ths.lookup i.val = none) := by
  have hkind : isLdmMma g0.instr = true := by rw [hg0]; rfl
  obtain ⟨W, hws, hWi, hWt⟩ := warp_lanes hn hgrp ht0 hc0 hkind huniq
  set base := t₀ / 32 * 32 with hbase
  have hb32 : base % 32 = 0 := by omega
  -- the warp's lanes as the perform lemma takes them
  have hq' : ∀ j, j < 32 → (W j).th.addr? a = some (q j) := by
    intro j hj
    have ht : base + j < n := by omega
    have hjw : (⟨base + j, ht⟩ : Fin n).val / 32 = t₀ / 32 := by simp only; omega
    have hmod : (base + j) % 32 = j := by omega
    have h1 := (hWt ⟨base + j, ht⟩ hjw).1
    simp only [hmod] at h1
    rw [h1]
    have := hq ⟨base + j, ht⟩ hjw
    simpa [hmod] using this
  have hperf := ldmatrix_x4_perform L s.sh base hb32 W (fun _ => ds) (fun _ => a)
    (fun l => by rw [hWi l, hg0]) (fun _ => hlen) q p V hq' hp hal hmb hv
  rw [hws] at hexec
  have hk0 : isLdmMma (W 0).instr = true := by rw [hWi 0]; exact hkind
  obtain ⟨hsh, hths⟩ := execWarp_perform hk0 hperf hexec
  refine ⟨hsh, ?_⟩
  -- the new thread of each lane of the warp
  have hlane : ∀ i : Fin n, ∃ σi : Nat × (SymGlobalWrite → Prop),
      (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv σi (match ths.lookup i.val with
        | some th => { th := th, cont := (s.threads i).cont.tail }
        | none => s.threads i) ∧ (∀ sw, σi.2 sw ↔ (σ i).2 sw) ∧
        σi.1 = (σ i).1 + (if i.val / 32 = t₀ / 32 then 1 else 0) ∧
        (i.val / 32 = t₀ / 32 → ∃ th, ths.lookup i.val = some th ∧
          th.cpGroups = (s.threads i).th.cpGroups ∧ th.status = (s.threads i).th.status) ∧
        (i.val / 32 ≠ t₀ / 32 → ths.lookup i.val = none) := by
    intro i
    have hlk : ths.lookup i.val = if base ≤ i.val ∧ i.val < base + 32 then
        some { setAll (W (i.val - base)).th ds ((List.range 4).map (ldx4Val V (i.val - base))) with
          wg := (setAll (W (i.val - base)).th ds ((List.range 4).map (ldx4Val V (i.val - base)))).wg.note
            ((((((List.range 32).map fun l => (base + l, W l)).lookup i.val).map (·.instr)).getD .ret)) }
        else none := by
      rw [hths, lookup_map_snd, lookup_range_map]
      split <;> rfl
    by_cases hiw : i.val / 32 = t₀ / 32
    · obtain ⟨hth, ⟨kt, hct⟩, hrun⟩ := hWt i hiw
      have hin : base ≤ i.val ∧ i.val < base + 32 := by omega
      have hsub : i.val - base = i.val % 32 := by omega
      rw [if_pos hin, hsub] at hlk
      rw [hlk]
      simp only [hct, List.tail_cons]
      have hnb : ∀ tgt, g0.instr ≠ .bra tgt := by intro tgt h; rw [hg0] at h; cases h
      obtain ⟨s0, r0, hS0, _, hs0, _, _, _⟩ := tinv_instr (hend i) (hexc i) (hinstr i) (hinv i) hct hnb
      obtain ⟨_, _, _, m, hocc, _, _⟩ := symStmtT_ldm_inv hs0 hg0
      refine ⟨((σ i).1 + 1, (σ i).2), tinv_after_coll (hnext i) (hend i) (hexc i) (hinstr i) (hinv i) hct hnb ?_ ?_ ?_,
        fun _ => Iff.rfl, by simp [hiw], fun _ => ⟨_, rfl, ?_, ?_⟩, fun h => absurd hiw h⟩
      rotate_left 3
      · simp only [setAll]; rw [thread_fold_set, hth]
      · simp only [setAll]; rw [thread_fold_set, hth]
      · intro s1 r1 hS hs hr
        obtain rfl : s0 = s1 := Option.some.inj (hS0.symm.trans hS)
        obtain ⟨h1, h2, h3, m', hocc', _, h6⟩ := symStmtT_ldm_inv hs hg0
        rw [occIs_unique hocc' hocc] at h6
        refine ⟨h1, h2, h3, h6 _ ?_⟩
        simp only [setAll]; rw [thread_fold_set, hth]
        exact describes_setTc (by simp [hlen]) hr (henv i hiw s0 hS0 m hocc)
      · simp only [setAll]; rw [thread_fold_set, hth]
      · simp only [setAll]; rw [thread_fold_set, hth, hrun]; simp
    · have hout : ¬ (base ≤ i.val ∧ i.val < base + 32) := by omega
      rw [if_neg hout] at hlk
      rw [hlk]
      exact ⟨σ i, hinv i, fun _ => Iff.rfl, by simp [hiw], fun h => absurd h hiw, fun _ => rfl⟩
  choose σ' hσ' using hlane
  exact ⟨σ', fun i => (hσ' i).1, fun i sw => (hσ' i).2.1 sw, fun i => (hσ' i).2.2.1,
    fun i => (hσ' i).2.2.2.1, fun i => (hσ' i).2.2.2.2⟩

include hinit hnext hend hafter hexc hinstr hdec hW hWc in
/-- One warp step at an `mma.sync.m16n8k16` (bf16, f32 accumulators): shared memory is unchanged and,
where the valuation's result items for each lane's occurrence read as the warp's products, every
lane's thread invariant holds again, one statement further on; lanes of other warps keep theirs. -/
theorem warp_sound_mma_trI {s : SCTAConfig 𝕜 n} {σ : ∀ i : Fin n, (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).State}
    (hinv : ∀ i, (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv (σ i) (s.threads i))
    {t₀ : Nat} {ws : List (Nat × Waiting 𝕜)} {ths : List (Nat × Thread 𝕜)} {sh' : CTAShared 𝕜}
    (hn : t₀ / 32 * 32 + 32 ≤ n)
    (hgrp : group s.laneState t₀ = .ok (some ws))
    (hexec : execWarp L ws s.sh = .ok (ths, sh'))
    {g0 : GInstr} {k0 : List Stmt} (ht0 : t₀ < n) (hc0 : (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0)
    {d a b c : List (Reg B32)} (hg0 : g0.instr = .mmaSync .m16n8k16 .bf16 d a b c false) (hlen : d.length = 4)
    (huniq : ∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
      g.site = g0.site → g = g0)
    (xa xb xc : Nat → Nat → 𝕜)
    (hA : ∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ i, i < 8 → (a[i / 2]?).bind
      (fun r => Tc.elemOfCell .bf16 (decide (i % 2 = 1)) ((s.threads t).th.regs.get r)) = some (xa (t.val % 32) i : ExtReal 𝕜))
    (hB : ∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ i, i < 4 → (b[i / 2]?).bind
      (fun r => Tc.elemOfCell .bf16 (decide (i % 2 = 1)) ((s.threads t).th.regs.get r)) = some (xb (t.val % 32) i : ExtReal 𝕜))
    (hC : ∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ i, i < 4 → (c[i]?).bind
      (fun r => FP.ofVal .fp32 ((s.threads t).th.regs.get r)) = some (xc (t.val % 32) i : ExtReal 𝕜))
    (henv : ∀ i : Fin n, i.val / 32 = t₀ / 32 → ∀ s0, S i (σ i).1 = some s0 →
      ∀ m, OccIs (envV i) M₀ K g0.site s0.regs.toSymRegs m →
      ∀ j v, ((List.range 4).map fun k => (Val.num .fp32 (↑(mmaAcc xa xb xc (i.val % 32) k) : ExtReal 𝕜) : Val 𝕜))[j]? = some v →
      ∀ u, envV i (tcVar g0.site 6 j m) = some u → Val.Agree .w32 u v ∧ u.IntFits .w32) :
    sh' = s.sh ∧
      ∃ σ' : ∀ i : Fin n, (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).State,
        (∀ i, (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv (σ' i) (match ths.lookup i.val with
          | some th => { th := th, cont := (s.threads i).cont.tail }
          | none => s.threads i)) ∧
        (∀ i sw, (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).execd (σ' i) sw ↔
          (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).execd (σ i) sw) ∧
        (∀ i, (σ' i).1 = (σ i).1 + (if i.val / 32 = t₀ / 32 then 1 else 0)) ∧
        (∀ i : Fin n, i.val / 32 = t₀ / 32 → ∃ th, ths.lookup i.val = some th ∧
          th.cpGroups = (s.threads i).th.cpGroups ∧ th.status = (s.threads i).th.status) ∧
        (∀ i : Fin n, i.val / 32 ≠ t₀ / 32 → ths.lookup i.val = none) := by
  have hkind : isLdmMma g0.instr = true := by rw [hg0]; rfl
  obtain ⟨W, hws, hWi, hWt⟩ := warp_lanes hn hgrp ht0 hc0 hkind huniq
  set base := t₀ / 32 * 32 with hbase
  have hb32 : base % 32 = 0 := by omega
  -- the warp's lanes as the perform lemma takes them
  have hlaneTh : ∀ l, l < 32 → ∃ t : Fin n, t.val / 32 = t₀ / 32 ∧ t.val % 32 = l ∧ (W l).th = (s.threads t).th := by
    intro l hl
    have ht : base + l < n := by omega
    have hjw : (⟨base + l, ht⟩ : Fin n).val / 32 = t₀ / 32 := by simp only; omega
    have hmod : (base + l) % 32 = l := by omega
    have h1 := (hWt ⟨base + l, ht⟩ hjw).1
    simp only [hmod] at h1
    exact ⟨⟨base + l, ht⟩, hjw, hmod, h1⟩
  have hperf := mma_perform L s.sh base hb32 W (fun _ => d) (fun _ => a) (fun _ => b) (fun _ => c)
    (fun l => by rw [hWi l, hg0]) xa xb xc
    (fun l hl i hi => by obtain ⟨t, htw, hlt, hth⟩ := hlaneTh l hl; rw [hth, ← hlt]; exact hA t htw i hi)
    (fun l hl i hi => by obtain ⟨t, htw, hlt, hth⟩ := hlaneTh l hl; rw [hth, ← hlt]; exact hB t htw i hi)
    (fun l hl i hi => by obtain ⟨t, htw, hlt, hth⟩ := hlaneTh l hl; rw [hth, ← hlt]; exact hC t htw i hi)
    (fun _ => hlen)
  rw [hws] at hexec
  have hk0 : isLdmMma (W 0).instr = true := by rw [hWi 0]; exact hkind
  obtain ⟨hsh, hths⟩ := execWarp_perform hk0 hperf hexec
  refine ⟨hsh, ?_⟩
  -- the new thread of each lane of the warp
  have hlane : ∀ i : Fin n, ∃ σi : Nat × (SymGlobalWrite → Prop),
      (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv σi (match ths.lookup i.val with
        | some th => { th := th, cont := (s.threads i).cont.tail }
        | none => s.threads i) ∧ (∀ sw, σi.2 sw ↔ (σ i).2 sw) ∧
        σi.1 = (σ i).1 + (if i.val / 32 = t₀ / 32 then 1 else 0) ∧
        (i.val / 32 = t₀ / 32 → ∃ th, ths.lookup i.val = some th ∧
          th.cpGroups = (s.threads i).th.cpGroups ∧ th.status = (s.threads i).th.status) ∧
        (i.val / 32 ≠ t₀ / 32 → ths.lookup i.val = none) := by
    intro i
    have hlk : ths.lookup i.val = if base ≤ i.val ∧ i.val < base + 32 then
        some { (d.zip ((List.range 4).map fun k => (Val.num .fp32 (↑(mmaAcc xa xb xc (i.val - base) k) : ExtReal 𝕜) : Val 𝕜))).foldl
            (fun th x => th.set x.1 x.2) (W (i.val - base)).th with
          wg := ((d.zip ((List.range 4).map fun k => (Val.num .fp32 (↑(mmaAcc xa xb xc (i.val - base) k) : ExtReal 𝕜) : Val 𝕜))).foldl
            (fun th x => th.set x.1 x.2) (W (i.val - base)).th).wg.note
            ((((((List.range 32).map fun l => (base + l, W l)).lookup i.val).map (·.instr)).getD .ret)) }
        else none := by
      rw [hths, lookup_map_snd, lookup_range_map]
      split <;> rfl
    by_cases hiw : i.val / 32 = t₀ / 32
    · obtain ⟨hth, ⟨kt, hct⟩, hrun⟩ := hWt i hiw
      have hin : base ≤ i.val ∧ i.val < base + 32 := by omega
      have hsub : i.val - base = i.val % 32 := by omega
      rw [if_pos hin, hsub] at hlk
      rw [hlk]
      simp only [hct, List.tail_cons]
      have hnb : ∀ tgt, g0.instr ≠ .bra tgt := by intro tgt h; rw [hg0] at h; cases h
      obtain ⟨s0, r0, hS0, _, hs0, _, _, _⟩ := tinv_instr (hend i) (hexc i) (hinstr i) (hinv i) hct hnb
      obtain ⟨_, _, _, m, hocc, _, _, _, _⟩ := symStmtT_mma_inv hs0 hg0
      have hfold := thread_fold_set d ((List.range 4).map fun k =>
        (Val.num .fp32 (↑(mmaAcc xa xb xc (i.val % 32) k) : ExtReal 𝕜) : Val 𝕜)) (W (i.val % 32)).th
      refine ⟨((σ i).1 + 1, (σ i).2), tinv_after_coll (hnext i) (hend i) (hexc i) (hinstr i) (hinv i) hct hnb ?_ ?_ ?_,
        fun _ => Iff.rfl, by simp [hiw], fun _ => ⟨_, rfl, ?_, ?_⟩, fun h => absurd hiw h⟩
      rotate_left 3
      · show ((d.zip _).foldl (fun (th : Thread 𝕜) (x : Reg B32 × Val 𝕜) => th.set x.1 x.2) _).cpGroups = _
        rw [hfold, hth]
      · show ((d.zip _).foldl (fun (th : Thread 𝕜) (x : Reg B32 × Val 𝕜) => th.set x.1 x.2) _).status = _
        rw [hfold, hth]
      · intro s1 r1 hS hs hr
        obtain rfl : s0 = s1 := Option.some.inj (hS0.symm.trans hS)
        obtain ⟨h1, h2, h3, m', hocc', _, _, _, h6⟩ := symStmtT_mma_inv hs hg0
        rw [occIs_unique hocc' hocc] at h6
        refine ⟨h1, h2, h3, h6 _ ?_⟩
        show (setTc _ _ _ _ _).DescribesVal _ _
          ((d.zip _).foldl (fun (th : Thread 𝕜) (x : Reg B32 × Val 𝕜) => th.set x.1 x.2) _).regs
        rw [hfold, hth]
        exact describes_setTc (by simp [hlen]) hr (henv i hiw s0 hS0 m hocc)
      · show ((d.zip _).foldl (fun (th : Thread 𝕜) (x : Reg B32 × Val 𝕜) => th.set x.1 x.2) _).sharedBase = _
        rw [hfold, hth]
      · show ((d.zip _).foldl (fun (th : Thread 𝕜) (x : Reg B32 × Val 𝕜) => th.set x.1 x.2) _).status ≠ _
        rw [hfold, hth, hrun]; simp
    · have hout : ¬ (base ≤ i.val ∧ i.val < base + 32) := by omega
      rw [if_neg hout] at hlk
      rw [hlk]
      exact ⟨σ i, hinv i, fun _ => Iff.rfl, by simp [hiw], fun h => absurd h hiw, fun _ => rfl⟩
  choose σ' hσ' using hlane
  exact ⟨σ', fun i => (hσ' i).1, fun i sw => (hσ' i).2.1 sw, fun i => (hσ' i).2.2.1,
    fun i => (hσ' i).2.2.2.1, fun i => (hσ' i).2.2.2.2⟩

include hinit hnext hend hafter hexc hinstr hdec hW hWc in
/-- One warp step at `bar.sync` (trace simulation). -/
theorem warp_sound_bar_trI {s : SCTAConfig 𝕜 n} {σ : ∀ i : Fin n, (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).State}
    (hinv : ∀ i, (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv (σ i) (s.threads i))
    {t₀ : Nat} {ws : List (Nat × Waiting 𝕜)} {ths : List (Nat × Thread 𝕜)} {sh' : CTAShared 𝕜}
    (hgrp : group s.laneState t₀ = .ok (some ws))
    (hexec : execWarp L ws s.sh = .ok (ths, sh'))
    {g0 : GInstr} {k0 : List Stmt} (ht0 : t₀ < n) (hc0 : (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0)
    {a : Operand B32} {b : Option (Operand B32)} (hg0 : g0.instr = .bar true a b)
    (huniq : ∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
      g.site = g0.site → g = g0) :
    sh'.global = s.sh.global ∧ sh'.shared = s.sh.shared ∧ sh'.inflight = s.sh.inflight ∧
      ∃ σ' : ∀ i : Fin n, (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).State,
        (∀ i, (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv (σ' i) (match ths.lookup i.val with
          | some th => { th := th, cont := (s.threads i).cont.tail }
          | none => s.threads i)) ∧
        (∀ i sw, (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).execd (σ' i) sw ↔
          (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).execd (σ i) sw) ∧
        (∀ i, (σ' i).1 = (σ i).1 + (if (ws.lookup i.val).isSome then 1 else 0)) := by
  have hw0 : ∃ w₀, s.laneState t₀ = .waiting w₀ := by
    cases hl : s.laneState t₀ with
    | waiting w => exact ⟨w, rfl⟩
    | _ => rw [group_of_not_waiting _ _ (by intro w hw; rw [hl] at hw; cases hw)] at hgrp; cases hgrp
  obtain ⟨w₀, hl0⟩ := hw0
  obtain ⟨_, g, k, hc, _, _, hw₀⟩ := laneState_waiting hl0
  rw [hc0] at hc
  injection hc with h1 h2
  injection h1 with h3
  subst h3; subst h2
  have hcol : w₀.instr.collective? = some true := by rw [hw₀, hg0]; rfl
  have hmem := group_aligned_mem hgrp hl0 hcol
  have hsame := PtxSem.Symbolic.Reconstruct.FootprintCert.group_mem_sameWarp hgrp
  -- each member waits at `g0` with its own thread
  have hat : ∀ p ∈ ws, ∃ (ht : p.1 < n) (kt : List Stmt), (s.threads ⟨p.1, ht⟩).cont = .instr g0 :: kt ∧
      p.2 = ⟨(s.threads ⟨p.1, ht⟩).th, g0.instr, g0.site⟩ := by
    intro p hp
    obtain ⟨hls, hinst⟩ := hmem p hp
    obtain ⟨ht, g', k', hc', _, _, hw'⟩ := laneState_waiting hls
    have hsite : g'.site = g0.site := by
      have := congrArg Waiting.inst hw'; rw [hinst, hw₀] at this; exact this.symm
    have hgg := huniq ⟨p.1, ht⟩ (hsame p hp) g' k' hc' hsite
    subst hgg
    exact ⟨ht, k', hc', hw'⟩
  -- the group is not empty: the lane that formed it is in it
  obtain ⟨w', hw'⟩ := PtxSem.Symbolic.Reconstruct.WarpBfly.group_bar_full hgrp hl0 (by rw [hw₀, hg0])
    (t₀ % 32) (Nat.mod_lt _ (by omega))
    (by rw [show t₀ / 32 * 32 + t₀ % 32 = t₀ by omega, hl0]; simp)
    (by rw [show t₀ / 32 * 32 + t₀ % 32 = t₀ by omega, hl0]; simp)
  obtain ⟨q, ws', hws⟩ : ∃ q ws', ws = q :: ws' := by
    cases ws with
    | nil => cases hw'
    | cons q ws' => exact ⟨q, ws', rfl⟩
  have hqI : q.2.instr = .bar true a b := by
    obtain ⟨_, _, _, hq⟩ := hat q (by rw [hws]; exact List.mem_cons_self)
    rw [hq]; exact hg0
  obtain ⟨res, hperf, hths⟩ := execWarp_perform_gen hws hqI hexec
  obtain ⟨bid, hres, hshd, hinf, hglob⟩ := perform_bar hws hqI hperf
  refine ⟨hglob, hshd, hinf, ?_⟩
  have hlane : ∀ i : Fin n, ∃ σi : Nat × (SymGlobalWrite → Prop),
      (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv σi (match ths.lookup i.val with
        | some th => { th := th, cont := (s.threads i).cont.tail }
        | none => s.threads i) ∧ (∀ sw, σi.2 sw ↔ (σ i).2 sw) ∧
        σi.1 = (σ i).1 + (if (ws.lookup i.val).isSome then 1 else 0) := by
    intro i
    rw [hths, hres, lookup_map_snd, lookup_map_snd]
    cases hlk : ws.lookup i.val with
    | none => exact ⟨σ i, hinv i, fun _ => Iff.rfl, by simp⟩
    | some w =>
      simp only [Option.map_some]
      have hpm := lookup_some_mem hlk
      obtain ⟨ht, kt, hct, hwe⟩ := hat _ hpm
      have hfin : (⟨i.val, ht⟩ : Fin n) = i := Fin.ext rfl
      rw [hfin] at hct hwe
      simp only [hct, List.tail_cons]
      simp only at hwe
      subst hwe
      have hnb : ∀ tgt, g0.instr ≠ .bra tgt := by intro tgt h; rw [hg0] at h; cases h
      refine ⟨((σ i).1 + 1, (σ i).2), tinv_after_coll (hnext i) (hend i) (hexc i) (hinstr i) (hinv i) hct hnb ?_ rfl
        (by simp), fun _ => Iff.rfl, by simp⟩
      intro s1 r1 _ hs hr
      obtain ⟨h1, h2, h3, h4⟩ := symStmtT_bar_inv hs hg0
      exact ⟨h1, h2, h3, h4 _ hr⟩
  choose σ' hσ' using hlane
  exact ⟨σ', fun i => (hσ' i).1, fun i sw => (hσ' i).2.1 sw, fun i => (hσ' i).2.2⟩


end Tr

end Sol.Tc.SymTc
