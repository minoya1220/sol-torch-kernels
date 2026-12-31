import Sol.Tc.TrWarpI
import Sol.Tc.WarpShfl

/-! # One warp step at a broadcast `shfl.sync.idx`, on per-thread traces

`warp_sound_shfl_tr` with each lane following its own trace (`trSimI`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Sol.Tc.SymTc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.WarpBfly (laneState_waiting lookup_map_fst mapM_ok' lookup_lane)
open PtxSem.Symbolic.Reconstruct.FootprintCert (group_mem_waiting group_shfl_fullMask group_mem_sameWarp)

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

/-- One warp step at the broadcast shuffle `shfl.sync.idx.b32 d, a, 0, 31, -1` (trace simulation):
no data changes, and each lane of the warp is one place further on, its `d` holding lane 0's `a`. -/
theorem warp_sound_shfl_trI {s : SCTAConfig 𝕜 n}
    {σ : ∀ i : Fin n, (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).State}
    (hinv : ∀ i, (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv (σ i) (s.threads i))
    {t₀ : Nat} {ws : List (Nat × Waiting 𝕜)} {ths : List (Nat × Thread 𝕜)} {sh' : CTAShared 𝕜}
    (hn' : t₀ / 32 * 32 + 32 ≤ n)
    (hgrp : group s.laneState t₀ = .ok (some ws))
    (hexec : execWarp L ws s.sh = .ok (ths, sh'))
    {g0 : GInstr} {k0 : List Stmt} (ht0 : t₀ < n) (hc0 : (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0)
    {d : Reg B32} {a : Operand B32} {z : Int}
    (hg0 : g0.instr = .shfl .idx d none a (.imm 0) (.imm 31) (.imm z)) (hz : z % 2 ^ 32 = 2 ^ 32 - 1)
    (hcol : ∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
      g.instr.collective?.isSome = true → g = g0)
    (hnoex : ∀ t : Fin n, t.val / 32 = t₀ / 32 → (s.threads t).th.status ≠ .exited ∧ (s.threads t).cont ≠ [])
    (henv : ∀ i : Fin n, i.val / 32 = t₀ / 32 → ∀ u, envV i (.warpValue g0.site 0 0) = some u →
      Val.Agree .w32 u ((s.threads ⟨t₀ / 32 * 32, by omega⟩).th.eval a) ∧ u.IntFits .w32) :
    sh' = s.sh ∧
      ∃ σ' : ∀ i : Fin n, (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).State,
        (∀ i, (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv (σ' i) (match ths.lookup i.val with
          | some th => { th := th, cont := (s.threads i).cont.tail }
          | none => s.threads i)) ∧
        (∀ i sw, (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).execd (σ' i) sw ↔
          (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).execd (σ i) sw) ∧
        (∀ i, (σ' i).1 = (σ i).1 + (if (ws.lookup i.val).isSome then 1 else 0)) ∧
        (∀ i th, ths.lookup i.val = some th →
          th.cpGroups = (s.threads i).th.cpGroups ∧ th.status = (s.threads i).th.status) ∧
        (∀ i : Fin n, ((ws.lookup i.val).isSome ↔ i.val / 32 = t₀ / 32)) ∧
        (∀ i : Fin n, ws.lookup i.val = none → ths.lookup i.val = none) := by
  set base := t₀ / 32 * 32 with hbase
  have hb32 : base % 32 = 0 := by omega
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
  have hsh : w₀.instr = .shfl .idx d none a (.imm 0) (.imm 31) (.imm z) := by rw [hw₀, hg0]
  have hmask : w₀.mask = some (2 ^ 32 - 1) := by
    rw [hw₀]
    simp only [Waiting.mask, hg0, Thread.int?, Thread.eval, Width.bits, Option.map_some]
    rw [hz]; rfl
  have hnoex' : ∀ l < 32, s.laneState (t₀ / 32 * 32 + l) ≠ .exited := by
    intro l hl
    have ht : t₀ / 32 * 32 + l < n := by omega
    obtain ⟨hne, hcne⟩ := hnoex ⟨_, ht⟩ (by simp; omega)
    unfold SCTAConfig.laneState
    rw [dif_pos ht]
    simp only
    rw [if_neg (by
      rintro (h | h)
      · exact hne h
      · exact hcne (List.isEmpty_iff.mp h))]
    split <;> (try split) <;> simp
  have hall' := group_shfl_fullMask hgrp hl0 hsh hmask PtxSem.Symbolic.Reconstruct.WarpBfly.testBit_full hnoex'
  have hmemw := group_mem_waiting hgrp
  have hsame := group_mem_sameWarp hgrp
  -- every lane of the warp: present, running, at `g0`
  have hlane : ∀ t, t / 32 = t₀ / 32 → ∃ (ht : t < n) (kt : List Stmt),
      (s.threads ⟨t, ht⟩).cont = .instr g0 :: kt ∧ (s.threads ⟨t, ht⟩).th.status = .running ∧
      s.laneState t = .waiting ⟨(s.threads ⟨t, ht⟩).th, g0.instr, g0.site⟩ := by
    intro t htw
    obtain ⟨w, hw⟩ := hall' (t % 32) (Nat.mod_lt _ (by omega))
    have heq : t₀ / 32 * 32 + t % 32 = t := by omega
    rw [heq] at hw
    have hlt := hmemw _ hw
    obtain ⟨ht, g', k', hc', hrun', hcol', hw'⟩ := laneState_waiting hlt
    have hgg := hcol ⟨t, ht⟩ htw g' k' hc' hcol'
    subst hgg
    exact ⟨ht, k', hc', hrun', by rw [hlt, hw']⟩
  let W : Nat → Waiting 𝕜 := fun t =>
    if h : t < n then ⟨(s.threads ⟨t, h⟩).th, g0.instr, g0.site⟩ else ⟨(s.threads ⟨t₀, ht0⟩).th, g0.instr, g0.site⟩
  have hws : ∀ p ∈ ws, p.2 = W p.1 ∧ base ≤ p.1 ∧ p.1 < base + 32 := by
    intro p hp
    have hpw := hsame p hp
    obtain ⟨ht, kt, _, _, hls⟩ := hlane p.1 hpw
    have h1 := hmemw p hp
    rw [hls] at h1
    refine ⟨?_, by omega, by omega⟩
    simp only [W, dif_pos ht]
    exact (LaneState.waiting.inj h1).symm
  have hall : ∀ l < 32, ∃ p ∈ ws, p.1 = base + l := by
    intro l hl
    obtain ⟨w, hw⟩ := hall' l hl
    exact ⟨_, hw, rfl⟩
  have hI : ∀ t, base ≤ t → t < base + 32 → (W t).instr = .shfl .idx d none a (.imm 0) (.imm 31) (.imm z) := by
    intro t _ _
    simp only [W]; split <;> exact hg0
  have hperf := perform_idx0 (L := L) (sh := s.sh) hb32 hws hall hI
  obtain ⟨q, ws', hwsq⟩ : ∃ q ws', ws = q :: ws' := by
    obtain ⟨p, hp, _⟩ := hall 0 (by omega)
    cases ws with
    | nil => cases hp
    | cons q ws' => exact ⟨q, ws', rfl⟩
  have hq := hws q (by rw [hwsq]; simp)
  obtain ⟨res, hres, hths⟩ := execWarp_perform_shfl hwsq (by rw [hq.1, hI q.1 hq.2.1 hq.2.2]) hexec
  rw [hperf] at hres
  simp only [Except.ok.injEq, Prod.mk.injEq] at hres
  obtain ⟨hres1, hsh'⟩ := hres
  refine ⟨hsh'.symm, ?_⟩
  have hbase_lt : base < n := by omega
  have hW0 : (W base).th = (s.threads ⟨base, hbase_lt⟩).th := by simp only [W, dif_pos hbase_lt]
  have hlaneF : ∀ i : Fin n, ∃ σi : Nat × (SymGlobalWrite → Prop),
      (trSimI hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv σi (match ths.lookup i.val with
        | some th => { th := th, cont := (s.threads i).cont.tail }
        | none => s.threads i) ∧ (∀ sw, σi.2 sw ↔ (σ i).2 sw) ∧
        σi.1 = (σ i).1 + (if (ws.lookup i.val).isSome then 1 else 0) ∧
        (∀ th, ths.lookup i.val = some th →
          th.cpGroups = (s.threads i).th.cpGroups ∧ th.status = (s.threads i).th.status) ∧
        (ws.lookup i.val = none → ths.lookup i.val = none) := by
    intro i
    rw [hths, ← hres1, lookup_map_snd, lookup_map_snd]
    cases hlk : ws.lookup i.val with
    | none => exact ⟨σ i, hinv i, fun _ => Iff.rfl, by simp, fun th hth => by simp at hth, fun _ => rfl⟩
    | some w =>
      simp only [Option.map_some]
      have hpm := lookup_some_mem hlk
      have hpw := hws _ hpm
      have hiw : i.val / 32 = t₀ / 32 := by have := hsame _ hpm; simpa using this
      obtain ⟨ht, kt, hct, hrun, _⟩ := hlane i.val hiw
      have hfin : (⟨i.val, ht⟩ : Fin n) = i := Fin.ext rfl
      rw [hfin] at hct hrun
      have hWi : (W i.val).th = (s.threads i).th := by simp only [W, dif_pos ht, hfin]
      simp only [hct, List.tail_cons, hWi, hW0]
      have hnb : ∀ tgt, g0.instr ≠ .bra tgt := by intro tgt h; rw [hg0] at h; cases h
      refine ⟨((σ i).1 + 1, (σ i).2), tinv_after_coll (hnext i) (hend i) (hexc i) (hinstr i) (hinv i) hct hnb ?_ ?_ ?_,
        fun _ => Iff.rfl, by simp, fun th hth => by obtain rfl := Option.some.inj hth; exact ⟨rfl, rfl⟩,
        fun h => by cases h⟩
      · intro s1 r1 _ hs hr
        obtain ⟨h1, h2, h3, _, h5⟩ := symStmtT_shfl_inv hs hg0
        refine ⟨h1, h2, h3, h5 _ ?_⟩
        show (s1.regs.toSymRegs.set B32 d.idx (.var (.warpValue g0.site 0 0))).DescribesVal (envV i) M₀
          ((s.threads i).th.set d ((s.threads ⟨base, hbase_lt⟩).th.eval a)).regs
        exact hr.set d (readsValBits_of_app1_eq (w := .w32) (x := .var (.warpValue g0.site 0 0))
          (fun u hu => henv i hiw u hu) (fun _ => ⟨rfl, rfl, rfl⟩) (fun h => by cases h) (fun h => by cases h))
      · rfl
      · show (s.threads i).th.status ≠ .exited
        rw [hrun]; simp
  choose σ' hσ' using hlaneF
  refine ⟨σ', fun i => (hσ' i).1, fun i sw => (hσ' i).2.1 sw, fun i => (hσ' i).2.2.1, fun i => (hσ' i).2.2.2.1,
    fun i => ⟨fun h => ?_, fun h => ?_⟩, fun i => (hσ' i).2.2.2.2⟩
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    have := hsame _ (lookup_some_mem hw)
    simpa using this
  · obtain ⟨p, hp, hpe⟩ := hall (i.val % 32) (Nat.mod_lt _ (by omega))
    have hpe' : p.1 = i.val := by omega
    have hl := lookup_isSome_of_mem hp
    rwa [hpe'] at hl

end Tr

end Sol.Tc.SymTc
