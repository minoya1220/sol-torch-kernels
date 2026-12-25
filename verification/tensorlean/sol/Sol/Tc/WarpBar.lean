import Sol.Tc.WarpLdm
import Reconstruct.WarpShared

/-! # One warp step at `bar.sync`, for `SymStmtT` derivations

The fork's `lane_after_bar` and `perform_bar` (`Reconstruct.WarpShared`), for this module's
derivations: a warp's arrival at a barrier changes no register and no data, and every arriving
lane's thread invariant holds again, one statement further on. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Sol.Tc.SymTc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.WarpBfly (laneState_waiting perform_bar ebind_ok eif_throw_ok)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem symStmtT_bar_inv {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R_env : Nat → Width → Prop} {K : Nat → Option Nat} {r r₁ : SymRegs} {g : GInstr}
    {ws : List SymGlobalWrite} {e : Bool} {sy : Bool} {a : Operand B32} {b : Option (Operand B32)}
    (hs : SymStmtT L tid envV M₀ R_env K r (.instr g) r₁ ws e) (hg : g.instr = .bar sy a b) :
    ws = [] ∧ e = false ∧ r₁.base = r.base ∧
      ∀ rf, r.DescribesVal envV M₀ rf → r₁.DescribesVal envV M₀ rf := by
  generalize hS : Stmt.instr g = S at hs
  induction hs with
  | instr_pure _ _ hnbar => cases hS; exact absurd hg (hnbar _ _ _)
  | instr_bar hgi => cases hS; exact ⟨rfl, rfl, rfl, fun _ h => h⟩
  | weaken hbase hpost _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih hS
    exact ⟨h1, h2, hbase.trans h3, fun rf hrf => hpost rf (h4 rf hrf)⟩
  | instr_shfl hgi => cases hS; rw [hg] at hgi; cases hgi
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

section Lane

variable {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Nat → Width → Prop} {K : Nat → Option Nat} {r_init r_final : SymRegs} {body : Stmt}
  {W_all : List SymGlobalWrite} {e : Bool}
  (hinit : ∀ rf : RegFile 𝕜,
      r_init.DescribesVal envV M₀ rf ∧
      r_init.BaseReadsVal envV M₀ { pc := 0, regs := rf, status := .running, sharedBase := L.sharedBase tid })
  (hbody : SymStmtT L tid envV M₀ R_env K r_init body r_final W_all e)

include hinit hbody in
theorem lane_after_barT {σ : SymRegs × (SymGlobalWrite → Prop)} {st : SThread 𝕜}
    (hinv : (hbody.toThreadSim hinit).inv σ st)
    {g : GInstr} {kᵢ : List Stmt} {sy : Bool} {a : Operand B32} {b : Option (Operand B32)}
    (hc : st.cont = .instr g :: kᵢ) (hgi : g.instr = .bar sy a b)
    {th' : Thread 𝕜} (hregs : th'.regs = st.th.regs) (hstat : th'.status ≠ .exited)
    (hsb : th'.sharedBase = st.th.sharedBase) :
    ∃ σ', (hbody.toThreadSim hinit).inv σ' { th := th', cont := kᵢ } ∧ ∀ sw, σ'.2 sw ↔ σ.2 sw := by
  obtain ⟨ws_rem, hr, hbase, _, hcont, hsub, hcov⟩ := hinv
  rw [hc] at hcont
  cases hcont with
  | @cons _ r₁ _ _ _ ws₁ ws₂ _ _ hs hk =>
    obtain ⟨hws1, _, hb1, hpost⟩ := symStmtT_bar_inv hs hgi
    subst hws1
    refine ⟨(r₁, σ.2), ⟨ws₂, ?_, ?_, ?_, hk, ?_, ?_⟩, fun _ => Iff.rfl⟩
    · apply hpost; rw [hregs]; exact hr
    · exact baseReadsVal_congr hbase hb1 hsb
    · intro hex; exact absurd hex hstat
    · intro sw hsw; exact hsub sw (by simpa using hsw)
    · intro sw hsw a' hrun
      rcases hcov sw hsw a' hrun with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa using h)

end Lane

/-- Every lane of an aligned group waits at the instance of the lane that formed it. -/
theorem group_aligned_mem {ls : Nat → LaneState 𝕜} {t₀ : Nat} {w₀ : Waiting 𝕜}
    {ws : List (Nat × Waiting 𝕜)}
    (h : group ls t₀ = .ok (some ws)) (hl0 : ls t₀ = .waiting w₀)
    (hcol : w₀.instr.collective? = some true) :
    ∀ p ∈ ws, ls p.1 = .waiting p.2 ∧ p.2.inst = w₀.inst := by
  intro p hp
  refine ⟨PtxSem.Symbolic.Reconstruct.FootprintCert.group_mem_waiting h p hp, ?_⟩
  unfold group at h
  rw [hl0] at h; dsimp only at h
  rw [hcol] at h; dsimp only at h
  have fin : ∀ (lanes : List Nat), lanes.mapM (fun t => match ls t with
      | .waiting w => if w.inst = w₀.inst then some (t, w) else none
      | _ => none) = some ws → p.2.inst = w₀.inst := by
    intro lanes h
    have h2 := mapM_some_forall₂ _ _ _ h
    obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp h2
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hp
    have := hget i (by rw [hlen]; exact hi) hi
    simp only [List.get_eq_getElem, hie] at this
    split at this
    · split at this
      · rename_i hi'; cases this; exact hi'
      · cases this
    · cases this
  split_ifs at h <;>
  · obtain ⟨lanes, _, h⟩ := ebind_ok h
    obtain ⟨_, h⟩ := eif_throw_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact fin lanes h

theorem lookup_some_mem {β : Type} {t : Nat} {w : β} :
    ∀ {xs : List (Nat × β)}, xs.lookup t = some w → (t, w) ∈ xs
  | [], h => by cases h
  | ⟨a, b⟩ :: xs, h => by
    simp only [List.lookup] at h
    by_cases hx : t = a
    · subst hx; simp at h; subst h; exact List.mem_cons_self
    · have hb : (t == a) = false := by simpa using hx
      rw [hb] at h
      exact List.mem_cons_of_mem _ (lookup_some_mem h)

theorem lookup_map_pres {α β : Type} (f : Nat × α → Nat × β) (hf : ∀ p, (f p).1 = p.1) (t : Nat) :
    ∀ xs : List (Nat × α), (xs.map f).lookup t = (xs.lookup t).map fun y => (f (t, y)).2
  | [] => rfl
  | ⟨a, b⟩ :: xs => by
    simp only [List.map_cons, List.lookup]
    have hfa : (f (a, b)) = (a, (f (a, b)).2) := by
      rw [show (a, (f (a, b)).2) = ((f (a, b)).1, (f (a, b)).2) by rw [hf]]
    rw [hfa]
    dsimp only
    by_cases hx : t = a
    · subst hx; simp
    · have hb : (t == a) = false := by simpa using hx
      rw [hb]; exact lookup_map_pres f hf t xs

/-- `execWarp` of a group whose first lane waits at an instruction that is neither a wgmma nor a
tcgen05 one: the collective, with each lane's wgmma record noted. -/
theorem execWarp_perform_gen {L : Launch 𝕜} {sh sh' : CTAShared 𝕜} {ws : List (Nat × Waiting 𝕜)}
    {ths : List (Nat × Thread 𝕜)} {q : Nat × Waiting 𝕜} {ws' : List (Nat × Waiting 𝕜)}
    (hws : ws = q :: ws') {sy : Bool} {a : Operand B32} {b : Option (Operand B32)}
    (hI : q.2.instr = .bar sy a b)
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

/-- One warp step at `bar.sync`: no data changes, and every arriving lane's thread invariant holds
again, one statement further on; other lanes keep theirs. -/
theorem warp_sound_bar {n : Nat} {L : Launch 𝕜} {envV : Fin n → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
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
    (hgrp : group s.laneState t₀ = .ok (some ws))
    (hexec : execWarp L ws s.sh = .ok (ths, sh'))
    {g0 : GInstr} {k0 : List Stmt} (ht0 : t₀ < n) (hc0 : (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0)
    {a : Operand B32} {b : Option (Operand B32)} (hg0 : g0.instr = .bar true a b)
    (huniq : ∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
      g.site = g0.site → g = g0) :
    sh'.global = s.sh.global ∧ sh'.shared = s.sh.shared ∧ sh'.inflight = s.sh.inflight ∧
      ∃ σ' : ∀ i : Fin n, ((hbody i).toThreadSim (hinit i)).State,
        (∀ i, ((hbody i).toThreadSim (hinit i)).inv (σ' i) (match ths.lookup i.val with
          | some th => { th := th, cont := (s.threads i).cont.tail }
          | none => s.threads i)) ∧
        (∀ i sw, ((hbody i).toThreadSim (hinit i)).execd (σ' i) sw ↔
          ((hbody i).toThreadSim (hinit i)).execd (σ i) sw) := by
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
  have hlane : ∀ i : Fin n, ∃ σi : SymRegs × (SymGlobalWrite → Prop),
      ((hbody i).toThreadSim (hinit i)).inv σi (match ths.lookup i.val with
        | some th => { th := th, cont := (s.threads i).cont.tail }
        | none => s.threads i) ∧ ∀ sw, σi.2 sw ↔ (σ i).2 sw := by
    intro i
    rw [hths, hres, lookup_map_snd, lookup_map_snd]
    cases hlk : ws.lookup i.val with
    | none => exact ⟨σ i, hinv i, fun _ => Iff.rfl⟩
    | some w =>
      simp only [Option.map_some]
      have hpm := lookup_some_mem hlk
      obtain ⟨ht, kt, hct, hwe⟩ := hat _ hpm
      have hfin : (⟨i.val, ht⟩ : Fin n) = i := Fin.ext rfl
      rw [hfin] at hct hwe
      simp only [hct, List.tail_cons]
      simp only at hwe
      subst hwe
      exact lane_after_barT (hinit i) (hbody i) (hinv i) hct hg0 rfl (by simp) rfl
  choose σ' hσ' using hlane
  exact ⟨σ', fun i => (hσ' i).1, fun i sw => (hσ' i).2 sw⟩

end Sol.Tc.SymTc
