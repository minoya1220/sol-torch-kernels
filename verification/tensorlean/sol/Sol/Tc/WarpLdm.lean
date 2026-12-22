import Sol.Tc.WarpGroup
import Sol.Tc.Mma
import Reconstruct.WarpBfly2

/-! # One warp step at `ldmatrix` and at `mma.sync`, in the CTA semantics

`warp_step_ldm` and `warp_step_mma`: when the CTA step performs a group at an `ldmatrix.x4` (no
`.trans`) or an `mma.sync.m16n8k16` (bf16, f32 accumulators), and every lane of the warp that is at
an instruction with that site is at that instruction, the group is the whole warp, shared memory is
unchanged, and each lane's new registers are the ones `ldmatrix_x4_perform` and `mma_perform`
give. Lanes of other warps are not touched. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Sol.Tc.SymTc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.WarpBfly (laneState_waiting lookup_map_fst)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The lanes of the warp of `t₀`, all at one instruction `g0` that the CTA step performs as one
group `ws`: what the group is and where each lane stands. -/
theorem warp_lanes {n : Nat} {s : SCTAConfig 𝕜 n} {t₀ : Nat} {ws : List (Nat × Waiting 𝕜)}
    (hn : t₀ / 32 * 32 + 32 ≤ n)
    (hgrp : group s.laneState t₀ = .ok (some ws))
    {g0 : GInstr} {k0 : List Stmt} (ht0 : t₀ < n) (hc0 : (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0)
    (hkind : isLdmMma g0.instr = true)
    (huniq : ∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
      g.site = g0.site → g = g0) :
    ∃ W : Nat → Waiting 𝕜,
      ws = (List.range 32).map (fun l => (t₀ / 32 * 32 + l, W l)) ∧
      (∀ l, (W l).instr = g0.instr) ∧
      ∀ t : Fin n, t.val / 32 = t₀ / 32 →
        (W (t.val % 32)).th = (s.threads t).th ∧
        (∃ kt, (s.threads t).cont = .instr g0 :: kt) ∧ (s.threads t).th.status = .running := by
  have hw0 : ∃ w₀, s.laneState t₀ = .waiting w₀ := by
    cases hl : s.laneState t₀ with
    | waiting w => exact ⟨w, rfl⟩
    | _ => rw [group_of_not_waiting _ _ (by intro w hw; rw [hl] at hw; cases hw)] at hgrp; cases hgrp
  obtain ⟨w₀, hl0⟩ := hw0
  obtain ⟨ht0', g, k, hc, hrun0, _, hw₀⟩ := laneState_waiting hl0
  rw [hc0] at hc
  injection hc with h1 h2
  injection h1 with h3
  subst h3; subst h2
  have hal : isLdmMma w₀.instr = true := by rw [hw₀]; exact hkind
  obtain ⟨hws, hlane⟩ := group_aligned hn hl0 hal hgrp
  set base := t₀ / 32 * 32 with hbase
  -- each lane of the warp at `g0`
  have hat : ∀ l < 32, ∃ (ht : base + l < n) (kt : List Stmt),
      (s.threads ⟨base + l, ht⟩).cont = .instr g0 :: kt ∧ (s.threads ⟨base + l, ht⟩).th.status = .running ∧
      waitOf s w₀ (base + l) = ⟨(s.threads ⟨base + l, ht⟩).th, g0.instr, g0.site⟩ := by
    intro l hl
    obtain ⟨hls, hinst⟩ := hlane l hl
    obtain ⟨ht, g', k', hc', hrun', _, hw'⟩ := laneState_waiting hls
    have hsite : g'.site = g0.site := by
      have := congrArg Waiting.inst hw'; rw [hinst, hw₀] at this; exact this.symm
    have hgg := huniq ⟨base + l, ht⟩ (by simp only; omega) g' k' hc' hsite
    subst hgg
    exact ⟨ht, k', hc', hrun', hw'⟩
  let W : Nat → Waiting 𝕜 := fun l => if l < 32 then waitOf s w₀ (base + l) else w₀
  refine ⟨W, ?_, ?_, ?_⟩
  · rw [hws]
    apply List.map_congr_left
    intro l hl
    simp only [W, if_pos (List.mem_range.mp hl)]
  · intro l
    simp only [W]
    split
    · rename_i hl
      obtain ⟨_, _, _, _, hwe⟩ := hat l hl
      rw [hwe]
    · rw [hw₀]
  · intro t htw
    have hl : t.val % 32 < 32 := Nat.mod_lt _ (by omega)
    have heq : base + t.val % 32 = t.val := by omega
    obtain ⟨ht, kt, hct, hrt, hwe⟩ := hat (t.val % 32) hl
    have hfin : (⟨base + t.val % 32, ht⟩ : Fin n) = t := Fin.ext heq
    rw [hfin] at hct hrt hwe
    refine ⟨?_, ⟨kt, hct⟩, hrt⟩
    simp only [W, if_pos hl, hwe]

/-- `execWarp` of a whole warp at an instruction that is neither a wgmma nor a tcgen05 one: the
collective, with each lane's wgmma record noted. -/
theorem execWarp_perform {L : Launch 𝕜} {sh sh' : CTAShared 𝕜} {base : Nat} {W : Nat → Waiting 𝕜}
    {ths : List (Nat × Thread 𝕜)} {res : List (Nat × Thread 𝕜)} {sh₁ : CTAShared 𝕜}
    (hkind : isLdmMma (W 0).instr = true)
    (hperf : performCollective L ((List.range 32).map fun l => (base + l, W l)) sh = .ok (res, sh₁))
    (hexec : execWarp L ((List.range 32).map fun l => (base + l, W l)) sh = .ok (ths, sh')) :
    sh' = sh₁ ∧ ths = res.map fun p => (p.1, { p.2 with wg := p.2.wg.note ((((((List.range 32).map fun l => (base + l, W l)).lookup p.1).map (·.instr)).getD .ret)) }) := by
  unfold execWarp at hexec
  simp only [List.head?_map, List.head?_range, if_neg (by decide : ¬ (32:ℕ) = 0), Option.map, Nat.add_zero] at hexec
  rcases isLdmMma_cases hkind with ⟨tr, ds, a, hw⟩ | ⟨sp, ty, d, a, b, c, f, hw⟩ <;>
  · rw [hw] at hexec
    dsimp only at hexec
    split_ifs at hexec
    all_goals try (simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hexec; done)
    rw [hperf] at hexec
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hexec
    exact ⟨hexec.2.symm, hexec.1.symm⟩

theorem lookup_range_map {β : Type} (base : Nat) (F : Nat → β) :
    ∀ (t : Nat), ((List.range 32).map fun l => (base + l, F l)).lookup t =
      if base ≤ t ∧ t < base + 32 then some (F (t - base)) else none := by
  intro t
  have hgen : ∀ (m : Nat) (k : Nat), ((List.range m).map fun l => (base + k + l, F (k + l))).lookup t =
      if base + k ≤ t ∧ t < base + k + m then some (F (t - base)) else none := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [List.lookup, Nat.add_zero]
      have hre : (((fun l => (base + k + l, F (k + l))) ∘ fun x => x + 1) : Nat → Nat × β) =
          fun l => (base + (k + 1) + l, F ((k + 1) + l)) := by
        funext l; simp only [Function.comp]
        rw [show k + (l + 1) = k + 1 + l by omega, show base + k + (l + 1) = base + (k + 1) + l by omega]
      rw [hre, ih (k + 1)]
      by_cases h : t = base + k
      · subst h; simp [Nat.add_sub_cancel_left]
      · have hb : (t == base + k) = false := by simpa using h
        rw [hb]
        dsimp only
        congr 1
        apply propext
        omega
  have := hgen 32 0
  simpa using this

theorem occIs_unique {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {K : Nat → Option Nat} {site : Nat}
    {r : SymRegs} {n m : Nat} (h1 : OccIs envV M₀ K site r n) (h2 : OccIs envV M₀ K site r m) : n = m := by
  unfold OccIs at h1 h2
  cases hK : K site with
  | none => rw [hK] at h1 h2; dsimp only at h1 h2; rw [h1, h2]
  | some k =>
    rw [hK] at h1 h2
    dsimp only at h1 h2
    rw [h1] at h2
    simp only [Option.some.injEq, Val.int.injEq, Nat.cast_inj] at h2
    exact h2

theorem lookup_map_snd {α β : Type} (G : Nat × α → β) (t : Nat) :
    ∀ xs : List (Nat × α), (xs.map fun p => (p.1, G p)).lookup t = (xs.lookup t).map fun y => G (t, y)
  | [] => rfl
  | ⟨a, b⟩ :: xs => by
    simp only [List.map_cons, List.lookup]
    by_cases hx : t = a
    · subst hx; simp
    · have hb : (t == a) = false := by simpa using hx
      rw [hb]; exact lookup_map_snd G t xs

/-- One warp step at an `ldmatrix.x4` (no `.trans`): shared memory is unchanged and, where the
valuation's result items for each lane's occurrence read as the rows the warp addresses, every
lane's thread invariant holds again, one statement further on; lanes of other warps keep theirs. -/
theorem warp_sound_ldm {n : Nat} {L : Launch 𝕜} {envV : Fin n → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R_env : Fin n → Nat → Width → Prop} {W_all : Fin n → List SymGlobalWrite} {body : Stmt}
    {K : Nat → Option Nat} {r_init r_final : Fin n → SymRegs} {e : Fin n → Bool}
    (hinit : ∀ (i : Fin n) (rf : RegFile 𝕜),
      (r_init i).DescribesVal (envV i) M₀ rf ∧
      (r_init i).BaseReadsVal (envV i) M₀
        { pc := 0, regs := rf, status := .running, sharedBase := L.sharedBase i.val })
    (hbody : ∀ i : Fin n, SymStmtT L i.val (envV i) M₀ (R_env i) K (r_init i) body (r_final i) (W_all i) (e i))
    {s : SCTAConfig 𝕜 n} {σ : ∀ i : Fin n, ((hbody i).toThreadSim (hinit i)).State}
    (hinv : ∀ i, ((hbody i).toThreadSim (hinit i)).inv (σ i) (s.threads i))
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
    (henv : ∀ i : Fin n, i.val / 32 = t₀ / 32 → ∀ m, OccIs (envV i) M₀ K g0.site (σ i).1 m →
      ∀ j v, ((List.range 4).map (ldx4Val V (i.val % 32)))[j]? = some v →
      ∀ u, envV i (tcVar g0.site 4 j m) = some u → Val.Agree .w32 u v ∧ u.IntFits .w32) :
    sh' = s.sh ∧
      ∃ σ' : ∀ i : Fin n, ((hbody i).toThreadSim (hinit i)).State,
        (∀ i, ((hbody i).toThreadSim (hinit i)).inv (σ' i) (match ths.lookup i.val with
          | some th => { th := th, cont := (s.threads i).cont.tail }
          | none => s.threads i)) ∧
        (∀ i sw, ((hbody i).toThreadSim (hinit i)).execd (σ' i) sw ↔
          ((hbody i).toThreadSim (hinit i)).execd (σ i) sw) := by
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
  have hlane : ∀ i : Fin n, ∃ σi : SymRegs × (SymGlobalWrite → Prop),
      ((hbody i).toThreadSim (hinit i)).inv σi (match ths.lookup i.val with
        | some th => { th := th, cont := (s.threads i).cont.tail }
        | none => s.threads i) ∧ ∀ sw, σi.2 sw ↔ (σ i).2 sw := by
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
      obtain ⟨m, hocc, _⟩ := lane_ldm_addr (hinit i) (hbody i) (hinv i) hct hg0
      refine lane_after_tc (hinit i) (hbody i) (hinv i) hct (role := 4) (n := m) (ds := ds)
        (fun r₁ ws e hs => ?_) (vs := (List.range 4).map (ldx4Val V (i.val % 32))) (by simp [hlen]) ?_ ?_ ?_ ?_
      · obtain ⟨h1, h2, h3, m', hocc', _, h6⟩ := symStmtT_ldm_inv hs hg0
        rw [occIs_unique hocc' hocc] at h6
        exact ⟨h1, h2, h3, h6⟩
      · simp only [setAll]; rw [thread_fold_set, hth]
      · simp only [setAll]; rw [thread_fold_set, hth]; exact hrun
      · simp only [setAll]; rw [thread_fold_set, hth]
      · exact henv i hiw m hocc
    · have hout : ¬ (base ≤ i.val ∧ i.val < base + 32) := by omega
      rw [if_neg hout] at hlk
      rw [hlk]
      exact ⟨σ i, hinv i, fun _ => Iff.rfl⟩
  choose σ' hσ' using hlane
  exact ⟨σ', fun i => (hσ' i).1, fun i sw => (hσ' i).2 sw⟩

/-- One warp step at an `mma.sync.m16n8k16` (bf16, f32 accumulators): shared memory is unchanged and,
where the valuation's result items for each lane's occurrence read as the warp's products, every
lane's thread invariant holds again, one statement further on; lanes of other warps keep theirs. -/
theorem warp_sound_mma {n : Nat} {L : Launch 𝕜} {envV : Fin n → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R_env : Fin n → Nat → Width → Prop} {W_all : Fin n → List SymGlobalWrite} {body : Stmt}
    {K : Nat → Option Nat} {r_init r_final : Fin n → SymRegs} {e : Fin n → Bool}
    (hinit : ∀ (i : Fin n) (rf : RegFile 𝕜),
      (r_init i).DescribesVal (envV i) M₀ rf ∧
      (r_init i).BaseReadsVal (envV i) M₀
        { pc := 0, regs := rf, status := .running, sharedBase := L.sharedBase i.val })
    (hbody : ∀ i : Fin n, SymStmtT L i.val (envV i) M₀ (R_env i) K (r_init i) body (r_final i) (W_all i) (e i))
    {s : SCTAConfig 𝕜 n} {σ : ∀ i : Fin n, ((hbody i).toThreadSim (hinit i)).State}
    (hinv : ∀ i, ((hbody i).toThreadSim (hinit i)).inv (σ i) (s.threads i))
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
    (henv : ∀ i : Fin n, i.val / 32 = t₀ / 32 → ∀ m, OccIs (envV i) M₀ K g0.site (σ i).1 m →
      ∀ j v, ((List.range 4).map fun k => (Val.num .fp32 (↑(mmaAcc xa xb xc (i.val % 32) k) : ExtReal 𝕜) : Val 𝕜))[j]? = some v →
      ∀ u, envV i (tcVar g0.site 6 j m) = some u → Val.Agree .w32 u v ∧ u.IntFits .w32) :
    sh' = s.sh ∧
      ∃ σ' : ∀ i : Fin n, ((hbody i).toThreadSim (hinit i)).State,
        (∀ i, ((hbody i).toThreadSim (hinit i)).inv (σ' i) (match ths.lookup i.val with
          | some th => { th := th, cont := (s.threads i).cont.tail }
          | none => s.threads i)) ∧
        (∀ i sw, ((hbody i).toThreadSim (hinit i)).execd (σ' i) sw ↔
          ((hbody i).toThreadSim (hinit i)).execd (σ i) sw) := by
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
  have hlane : ∀ i : Fin n, ∃ σi : SymRegs × (SymGlobalWrite → Prop),
      ((hbody i).toThreadSim (hinit i)).inv σi (match ths.lookup i.val with
        | some th => { th := th, cont := (s.threads i).cont.tail }
        | none => s.threads i) ∧ ∀ sw, σi.2 sw ↔ (σ i).2 sw := by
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
      obtain ⟨m, hocc, _⟩ := lane_mma_opnd (hinit i) (hbody i) (hinv i) hct hg0
      have hfold := thread_fold_set d ((List.range 4).map fun k =>
        (Val.num .fp32 (↑(mmaAcc xa xb xc (i.val % 32) k) : ExtReal 𝕜) : Val 𝕜)) (W (i.val % 32)).th
      refine lane_after_tc (hinit i) (hbody i) (hinv i) hct (role := 6) (n := m) (ds := d)
        (fun r₁ ws e hs => ?_) (vs := (List.range 4).map fun k =>
          (Val.num .fp32 (↑(mmaAcc xa xb xc (i.val % 32) k) : ExtReal 𝕜) : Val 𝕜)) (by simp [hlen]) ?_ ?_ ?_ ?_
      · obtain ⟨h1, h2, h3, m', hocc', _, _, _, h6⟩ := symStmtT_mma_inv hs hg0
        rw [occIs_unique hocc' hocc] at h6
        exact ⟨h1, h2, h3, h6⟩
      · show ((d.zip _).foldl (fun (th : Thread 𝕜) (x : Reg B32 × Val 𝕜) => th.set x.1 x.2) _).regs = _
        rw [hfold, hth]
      · show ((d.zip _).foldl (fun (th : Thread 𝕜) (x : Reg B32 × Val 𝕜) => th.set x.1 x.2) _).status = _
        rw [hfold, hth]; exact hrun
      · show ((d.zip _).foldl (fun (th : Thread 𝕜) (x : Reg B32 × Val 𝕜) => th.set x.1 x.2) _).sharedBase = _
        rw [hfold, hth]
      · exact henv i hiw m hocc
    · have hout : ¬ (base ≤ i.val ∧ i.val < base + 32) := by omega
      rw [if_neg hout] at hlk
      rw [hlk]
      exact ⟨σ i, hinv i, fun _ => Iff.rfl⟩
  choose σ' hσ' using hlane
  exact ⟨σ', fun i => (hσ' i).1, fun i sw => (hσ' i).2 sw⟩

end Sol.Tc.SymTc
