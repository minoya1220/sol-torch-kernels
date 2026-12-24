import Sol.Tc.TrWarp
import Reconstruct.WarpBfly2

/-! # One warp step at a broadcast `shfl.sync.idx`, on the trace simulation

The GEMM's one shuffle, `shfl.sync.idx.b32 d, a, 0, 31, -1`, gives every lane lane 0's `a` (the
kernel uses it to share the base of its dynamic shared memory). `perform_idx0` is that step on
the warp semantics, `symStmtT_shfl_inv` reads the shuffle's `SymStmtT` rule back, and
`warp_sound_shfl_tr` is the warp step for lanes on the trace simulation: each lane is one place
further on, its destination register holding the valuation's incoming value, which the kernel's
valuation must make lane 0's outgoing one. -/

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

theorem symStmtT_shfl_inv {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R_env : Nat → Width → Prop} {K : Nat → Option Nat} {r r₁ : SymRegs} {g : GInstr}
    {ws : List SymGlobalWrite} {e : Bool}
    {mode : ShflMode} {d : Reg B32} {p : Option (Reg .pred)} {a b c m : Operand B32}
    (hs : SymStmtT L tid envV M₀ R_env K r (.instr g) r₁ ws e) (hg : g.instr = .shfl mode d p a b c m) :
    ws = [] ∧ e = false ∧ r₁.base = r.base ∧
      (r.opnd a).evalVal envV M₀ = envV (.warpValue g.site 1 0) ∧
      ∀ rf, (r.set B32 d.idx (.var (.warpValue g.site 0 0))).DescribesVal envV M₀ rf →
        r₁.DescribesVal envV M₀ rf := by
  generalize hS : Stmt.instr g = S at hs
  induction hs with
  | instr_pure _ hnshfl => cases hS; exact absurd hg (hnshfl _ _ _ _ _ _ _)
  | instr_shfl hgi hguard hsrc =>
    cases hS
    rw [hg] at hgi
    cases hgi
    exact ⟨rfl, rfl, rfl, hsrc, fun _ h => h⟩
  | weaken hbase hpost _ ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih hS
    exact ⟨h1, h2, hbase.trans h3, h4, fun rf hrf => hpost rf (h5 rf hrf)⟩
  | instr_bar hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ldsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_stsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ldvsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_stshw hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ldm hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_mma hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_cpa hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ret hret => cases hS; rw [hg] at hret; cases hret
  | instr_st hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_st8 hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_stv hgi => cases hS; rw [hg] at hgi; cases hgi
  | skip => cases hS
  | seq => cases hS
  | ite_true => cases hS
  | ite_false => cases hS
  | ite_merge => cases hS
  | doWhile_base => cases hS
  | doWhile_step => cases hS

theorem execWarp_perform_shfl {L : Launch 𝕜} {sh sh' : CTAShared 𝕜} {ws : List (Nat × Waiting 𝕜)}
    {ths : List (Nat × Thread 𝕜)} {q : Nat × Waiting 𝕜} {ws' : List (Nat × Waiting 𝕜)}
    (hws : ws = q :: ws') {mode : ShflMode} {d : Reg B32} {p : Option (Reg .pred)} {a b c m : Operand B32}
    (hI : q.2.instr = .shfl mode d p a b c m)
    (hexec : execWarp L ws sh = .ok (ths, sh')) :
    ∃ res, performCollective L ws sh = .ok (res, sh') ∧
      ths = res.map fun p => (p.1, { p.2 with wg := p.2.wg.note (((ws.lookup p.1).map (·.instr)).getD .ret) }) := by
  have hexec' := hexec
  rw [hws] at hexec'
  unfold execWarp at hexec'
  simp only [List.head?_cons] at hexec'
  rw [hI] at hexec'
  dsimp only at hexec'
  split_ifs at hexec'
  all_goals try (simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hexec'; done)
  cases hpc : performCollective L (q :: ws') sh with
  | error err => rw [hpc] at hexec'; simp [bind, Except.bind] at hexec'
  | ok v =>
    rw [hpc] at hexec'
    obtain ⟨res, sh₁⟩ := v
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hexec'
    obtain ⟨h1, h2⟩ := hexec'
    subst h2
    exact ⟨res, by rw [hws]; exact hpc, by rw [← h1, hws]⟩

/-- A full warp at `shfl.sync.idx.b32 d, a, 0, 31, m`: every lane gets lane 0's `a`, and the
shared state stays. -/
theorem perform_idx0 {L : Launch 𝕜} {sh : CTAShared 𝕜} {ws : List (Nat × Waiting 𝕜)} {base : Nat}
    (hb : base % 32 = 0) {W : Nat → Waiting 𝕜} {d : Reg B32} {a m : Operand B32}
    (hws : ∀ p ∈ ws, p.2 = W p.1 ∧ base ≤ p.1 ∧ p.1 < base + 32)
    (hall : ∀ l < 32, ∃ p ∈ ws, p.1 = base + l)
    (hI : ∀ t, base ≤ t → t < base + 32 → (W t).instr = .shfl .idx d none a (.imm 0) (.imm 31) m) :
    performCollective L ws sh = .ok (ws.map (fun p => (p.1, (W p.1).th.set d ((W base).th.eval a))), sh) := by
  obtain ⟨p0, hp0, hp0e⟩ := hall 0 (by omega)
  cases ws with
  | nil => cases hp0
  | cons q ws' =>
    have hq := hws q (by simp)
    unfold performCollective
    simp only [List.head?_cons]
    rw [hq.1, hI q.1 hq.2.1 hq.2.2]
    dsimp only
    rw [PtxSem.Symbolic.Reconstruct.WarpBfly.filterMap_eq_map_of' _ (fun x : Nat × Waiting 𝕜 => (x.1 % 32, x.2.th.eval a)) _ (by
      intro x hx
      have hx' := hws x hx
      simp [hx'.1, hI x.1 hx'.2.1 hx'.2.2])]
    have hsrc : (q :: ws').map (fun x : Nat × Waiting 𝕜 => (x.1 % 32, x.2.th.eval a)) =
        (q :: ws').map (fun x : Nat × Waiting 𝕜 => (x.1 % 32, (W x.1).th.eval a)) := by
      apply List.map_congr_left
      intro x hx
      rw [(hws x hx).1]
    rw [hsrc]
    have hkey : ∀ x ∈ q :: ws', base ≤ x.1 ∧ x.1 < base + 32 := fun x hx => (hws x hx).2
    rw [mapM_ok' _ (fun p : Nat × Waiting 𝕜 => (p.1, (W p.1).th.set d ((W base).th.eval a)))]
    · rfl
    · intro x hx
      have hx' := hws x hx
      have hk1 : (W x.1).th.int? (Operand.imm 0 : Operand B32) = some 0 := by
        simp only [Thread.int?, Thread.eval]; rfl
      have h31 : (W x.1).th.int? (Operand.imm 31 : Operand B32) = some 31 := by
        simp only [Thread.int?, Thread.eval]; rfl
      have hmem : base + 0 ∈ (q :: ws').map Prod.fst := by
        obtain ⟨p, hp, hpe⟩ := hall 0 (by omega)
        exact List.mem_map.mpr ⟨p, hp, hpe⟩
      have hlk := lookup_lane (fun t => (W t).th.eval a) base 0 hb (by omega) ((q :: ws').map Prod.fst)
        (fun t ht => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
          exact hkey p hp) hmem
      rw [List.map_map] at hlk
      rw [hx'.1, hI x.1 hx'.2.1 hx'.2.2]
      simp only [hk1, h31, show (0 : Int).toNat = 0 from rfl, show (31 : Int).toNat = 31 from rfl,
        show 31 / 256 % 32 = 0 by decide, show 31 % 32 = 31 by decide, show 0 % 32 = 0 by decide,
        Nat.and_zero, Nat.zero_and, Nat.zero_or, show (31 ^^^ 0) = 31 by decide,
        show (31 &&& 31) = 31 by decide, Nat.zero_le, decide_true, ↓reduceIte, Int.toNat_natCast,
        Int.toNat_zero]
      have hlk' : (List.map (fun x : Nat × Waiting 𝕜 => (x.1 % 32, (W x.1).th.eval a)) (q :: ws')).lookup 0 =
          some ((W base).th.eval a) := by
        simpa [Function.comp_def] using hlk
      rw [hlk']
      rfl

section Tr

variable {n : Nat} {L : Launch 𝕜} {envV : Fin n → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Fin n → Nat → Width → Prop} {K : Nat → Option Nat}
  {iexec : PureRegs → GInstr → Option PureExecResult} {dec : SymTerm → Option Bool}
  {S : Nat → Option TSt} {body : Stmt} {W_all : Fin n → List SymGlobalWrite}
  (hinit : ∀ (i : Fin n) (rf : RegFile 𝕜),
    (S 0).isSome ∧ (∀ s, S 0 = some s → s.cont = [body] ∧ s.exited = false ∧
      s.regs.toSymRegs.DescribesVal (envV i) M₀ rf ∧
      s.regs.toSymRegs.BaseReadsVal (envV i) M₀
        { pc := 0, regs := rf, status := .running, sharedBase := L.sharedBase i.val }))
  (hnext : ∀ k s s' r, S k = some s → tstep iexec dec s = some (s', r) → S (k + 1) = some s')
  (hend : ∀ k s, S k = some s → tstep iexec dec s = none → s.cont = [] ∨ s.exited = true)
  (hafter : ∀ k s, S k = some s → tstep iexec dec s = none → ∀ k', k < k' → S k' = none)
  (hexc : ∀ k s, S k = some s → s.exited = true → s.cont = [])
  (hinstr : ∀ (i : Fin n) k s gi rest r, S k = some s → s.cont = .instr gi :: rest → iexec s.regs gi = some r →
    SymStmtT L i.val (envV i) M₀ (R_env i) K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs r.writes r.mayExit)
  (hdec : ∀ (i : Fin n) g b, dec g = some b → g.evalVal (envV i) M₀ = some (.int (if b then 1 else 0)))
  (hW : ∀ (i : Fin n) k sw, sw ∈ writesAt iexec dec S k → sw ∈ W_all i)
  (hWc : ∀ (i : Fin n), ∀ sw ∈ W_all i, ∃ k, sw ∈ writesAt iexec dec S k)

theorem lookup_isSome_of_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {p : α × β}
    (h : p ∈ l) : (l.lookup p.1).isSome := by
  induction l with
  | nil => cases h
  | cons q l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [List.lookup]
    · simp only [List.lookup]
      split
      · rfl
      · exact ih h

include hinit hnext hend hafter hexc hinstr hdec hW hWc in
/-- One warp step at the broadcast shuffle `shfl.sync.idx.b32 d, a, 0, 31, -1` (trace simulation):
no data changes, and each lane of the warp is one place further on, its `d` holding lane 0's `a`. -/
theorem warp_sound_shfl_tr {s : SCTAConfig 𝕜 n}
    {σ : ∀ i : Fin n, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).State}
    (hinv : ∀ i, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv (σ i) (s.threads i))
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
      ∃ σ' : ∀ i : Fin n, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).State,
        (∀ i, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv (σ' i) (match ths.lookup i.val with
          | some th => { th := th, cont := (s.threads i).cont.tail }
          | none => s.threads i)) ∧
        (∀ i sw, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).execd (σ' i) sw ↔
          (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).execd (σ i) sw) ∧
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
      (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv σi (match ths.lookup i.val with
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
      refine ⟨((σ i).1 + 1, (σ i).2), tinv_after_coll hnext hend hexc (hinstr i) (hinv i) hct hnb ?_ ?_ ?_,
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
