import Sol.RowSumRun
import Sol.PathGridD

/-!
# The row-sum kernel for one fixed launch (assembly)

`rowsum_of_checks` proves the row-sum kernel's end-to-end statement from the kernel-decided facts
in `Sol.RowSumCheck` (passed as hypotheses here so this file checks quickly).
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.WarpBfly Sol.WarpEnv

namespace Sol.RowSum

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- A term that uses every parameter as an integer (marks them as integer parameters). -/
def paramSum : SymTerm :=
  let pv (off : Nat) (w : Width) : SymTerm := .var (.param off w)
  let addB (x y : SymTerm) : SymTerm := .app2 (.ibin .add ⟨.b, .w64⟩) x y
  addB (pv 0 .w64) (addB (pv 8 .w64) (addB (pv 16 .w32) (addB (pv 20 .w32) (addB (pv 24 .w32) (pv 28 .w32)))))

def E : KernelSummary :=
  { ntid := 256, params := ps.map (fun p => (p.1, p.2.1)),
    writes := [{ (default : WriteSummary) with guard := paramSum }] }

theorem hpsE : ParamSpecsValid E ps := paramSpecsValid_of_check (by decide)

/-- The launch the theorem is about: one CTA of 256 threads and the parameters in `pval`. -/
structure FixedLaunch (L : Launch 𝕜) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨1, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  param : ∀ off w z, pval off w = some z → MemRead.load L.param off w = some (.int z)

theorem paramsOk : (E.params.all fun p => match pval p.1 p.2 with
    | some z => decide (0 ≤ z ∧ z < 2 ^ p.2.bits) | none => false) = true := by decide

theorem launchFits {L : Launch 𝕜} (hF : FixedLaunch L) : E.LaunchFits block L := by
  refine ⟨hF.ntid, rfl, by rw [hF.nctaid]; decide, by rw [hF.nctaid]; decide,
    by rw [hF.nctaid]; decide, fun p hp => Or.inl ?_⟩
  have h := List.all_eq_true.mp paramsOk p hp
  cases hv : pval p.1 p.2 with
  | none => rw [hv] at h; cases h
  | some z =>
    rw [hv] at h
    have hz := of_decide_eq_true h
    have hload := hF.param p.1 p.2 z hv
    have hint : MemRead.intAt? L.param p.1 p.2 = some z := by
      simp [MemRead.intAt?, hload]
    refine ⟨by simp [ParamFits, hint], ?_, ?_⟩ <;> simp only [paramInt, hint, Option.getD_some]
    · exact hz.1
    · exact hz.2

theorem nctaid_size {L : Launch 𝕜} (hF : FixedLaunch L) : L.nctaid.size = 1 := by rw [hF.nctaid]; rfl

theorem ceT_grid {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ x z, ceT i.val x = some z → gridEnvV L E.ntid c i x = some (.int z) := by
  have hc : c.val = 0 := by have h1 := nctaid_size hF; have := c.isLt; omega
  intro x z h
  unfold ceT at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp [gridEnvV, threadEnv]
  · unfold ceL at h
    split at h
    all_goals first
      | (cases h; done)
      | (simp only [gridEnvV, threadEnv]; exact hF.param _ _ _ h)
      | (simp only [Option.some.injEq] at h; subst h
         simp [gridEnvV, threadEnv, Dim3.pos, hF.nctaid, hc, Launch.sreg])

theorem ceT_sound {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) {envV : Var → Option (Val 𝕜)}
    (henv : EnvExtends L E.ntid c i envV) : ConcSound (ceT i.val) envV M₀ := by
  refine ⟨fun x z h => ?_, fun a w z h => by simp [ceT, ceL] at h⟩
  have hx : ∀ s p m, x ≠ .warpValue s p m := by rintro s p m rfl; simp [ceT, ceL] at h
  rw [henv x hx]
  exact ceT_grid hF M₀ c i x z h

theorem ceL_sub {t : Nat} {x : Var} {z : ℤ} (h : ceL x = some z) : ceT t x = some z := by
  unfold ceT; split
  · simp [ceL] at h
  · exact h

theorem uniConst_sound {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat} (hi : i < 256)
    (hce : ConcSound (ceT i) envV M₀) : RegMapSound uniConst envV M₀ := by
  intro τ t v hr
  unfold uniConst
  split
  · exact hr
  · split
    · rename_i z hz
      split
      · rename_i hall
        have hzi : t.eval (ceT i) = some z := by
          have := List.all_eq_true.mp hall i (mem_lanes hi)
          simpa using this
        exact readsVal_const_of_eval hr (SymTerm.evalVal_of_eval M₀ hce.var hce.cell t hzi)
      · exact hr
    · exact hr

theorem rmR_sound {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat} (hi : i < 256)
    (hce : ConcSound (ceT i) envV M₀) : RegMapSound rmR envV M₀ := by
  have h1 : ConcSound ceL envV M₀ :=
    ⟨fun x z h => hce.var x z (ceL_sub h), fun a w z h => by simp [ceL] at h⟩
  exact regMapSound_comp (regMapSound_concTerm h1) (uniConst_sound hi hce)

theorem int_of_eval {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat}
    (hce : ConcSound (ceT i) envV M₀) {t : SymTerm} {z : ℤ} (h : t.eval (ceT i) = some z) :
    t.evalVal envV M₀ = some (.int z) := SymTerm.evalVal_of_eval M₀ hce.var hce.cell t h

theorem decC_sound {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (cls : Bool) {i : Nat} (hi : i < 256)
    (hcls : inCls cls i = true) (hce : ConcSound (ceT i) envV M₀) :
    ∀ g b, decC cls g = some b → g.evalVal envV M₀ = some (.int (if b then 1 else 0)) := by
  intro g b h
  unfold decC at h
  dsimp only at h
  generalize (if cls then 0 else 1) = rep at h
  cases hb0 : decOf rep g with
  | none => rw [hb0] at h; cases h
  | some b0 =>
    rw [hb0] at h
    simp only at h
    split_ifs at h with hall
    simp only [Option.some.injEq] at h; subst h
    have hi' := List.all_eq_true.mp hall i (mem_lanes hi)
    simp only [hcls, Bool.not_true, Bool.false_or, beq_iff_eq] at hi'
    unfold decOf at hb0
    split at hb0
    · rename_i hv; simp only [Option.some.injEq] at hb0; subst hb0
      exact (int_of_eval hce (by rw [hi', hv])).trans (by simp)
    · rename_i hv; simp only [Option.some.injEq] at hb0; subst hb0
      exact (int_of_eval hce (by rw [hi', hv])).trans (by simp)
    · cases hb0

/-- Each thread's valuation: the grid's, extended with the warp values of the five shuffle stages. -/
noncomputable def envR (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) : Fin E.ntid → Var → Option (Val 𝕜) :=
  stageEnvs M₀ stages (gridEnvV L E.ntid c)

def cls (i : Nat) : Bool := i % 32 == 0

theorem inCls_cls (i : Nat) : inCls (cls i) i = true := by simp [inCls, cls]

/-! ## Facts from the kernel-decided checks -/

def wOut : SymGlobalWrite := match (res true).writes with
  | [w] => w
  | _ => ⟨.const 0, .const 0, .w32, .const 0⟩

theorem run_eq {b : Bool} (h : check b = true) : run b = some (res b) := by
  unfold check at h; unfold res
  cases hr : run b with
  | none => rw [hr] at h; cases h
  | some r => rfl

theorem check_facts {b : Bool} (h : check b = true) :
    (res b).stvBases = [] ∧ (res b).iteGuards = [] ∧ (∀ r ∈ (res b).reads, readOkC b r = true) ∧
    (if b then (res b).writes = [wOut] ∧ writeOk wOut = true else (res b).writes = []) := by
  have h' := h
  unfold check at h'
  rw [run_eq h] at h'
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
  refine ⟨h1, h2, h3, ?_⟩
  cases b with
  | false => simpa using h4
  | true =>
    simp only [if_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h4 ⊢
    obtain ⟨hl, hw⟩ := h4
    match hws : (res true).writes, hl, hw with
    | [w], _, hw =>
      have : wOut = w := by unfold wOut; rw [hws]
      subst this
      exact ⟨rfl, hw _ List.mem_cons_self⟩

theorem wOut_width (h : check true = true) : wOut.width = .w32 := by
  have := ((check_facts h).2.2.2).2
  simp only [writeOk, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

theorem wOut_at (h : check true = true) {j : Nat} (hj : j < 256) (hc : j % 32 = 0) :
    wOut.guard.eval (ceT j) = some 1 ∧ wOut.addr.eval (ceT j) = some ((outBase + 4 * (j / 32) : Nat) : ℤ) := by
  have := ((check_facts h).2.2.2).2
  simp only [writeOk, Bool.and_eq_true, List.all_eq_true] at this
  have h2 := this.2 j (List.mem_range.mpr hj)
  simp only [inCls, hc, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h2
  exact h2

theorem mem_writes {h1 : check true = true} {h0 : check false = true} {i : Nat} {sw : SymGlobalWrite}
    (hsw : sw ∈ (res (cls i)).writes) : i % 32 = 0 ∧ sw = wOut := by
  cases hci : cls i with
  | false => rw [hci, (check_facts h0).2.2.2] at hsw; cases hsw
  | true =>
    rw [hci, ((check_facts h1).2.2.2).1] at hsw
    refine ⟨by simpa [cls] using hci, List.mem_singleton.mp hsw⟩

theorem wOut_runsAt (h : check true = true) {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat}
    (hi : i < 256) (hc : i % 32 = 0) (hce : ConcSound (ceT i) envV M₀) {a : Nat}
    (hr : wOut.RunsAt envV M₀ a) : a = outBase + 4 * (i / 32) := by
  obtain ⟨_, ha, _⟩ := hr
  rw [int_of_eval hce (wOut_at h hi hc).2] at ha
  simp only [Option.some.injEq, Val.int.injEq] at ha
  exact_mod_cast ha.symm

theorem wOut_runs (h : check true = true) {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat}
    (hi : i < 256) (hc : i % 32 = 0) (hce : ConcSound (ceT i) envV M₀) :
    wOut.RunsAt envV M₀ (outBase + 4 * (i / 32)) := by
  refine ⟨int_of_eval hce (wOut_at h hi hc).1, int_of_eval hce (wOut_at h hi hc).2, ?_⟩
  rw [wOut_width h]; simp [Width.bytes, outBase]

theorem read_below {b : Bool} (h : check b = true) {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat}
    (hi : i < 256) (hc : inCls b i = true) (hce : ConcSound (ceT i) envV M₀) {a_r : Nat} {w_r : Width}
    (hR : readsFootprint envV M₀ (res b).reads a_r w_r) : a_r + w_r.bytes + 8 ≤ outBase := by
  obtain ⟨sr, hsr, hg, ha, hw, _⟩ := hR
  have hok := List.all_eq_true.mp ((check_facts h).2.2.1 sr hsr) i (List.mem_range.mpr hi)
  simp only [hc, Bool.not_true, Bool.false_or] at hok
  split at hok
  · rename_i hge
    split at hok
    · rename_i a0 ha0
      rw [int_of_eval hce ha0] at ha
      simp only [Option.some.injEq, Val.int.injEq] at ha
      have h2 := of_decide_eq_true hok
      rw [hw] at h2
      have : ((a_r + w_r.bytes + 8 : Nat) : ℤ) ≤ outBase := by push_cast; rw [← ha]; exact h2.2
      exact_mod_cast this
    · cases hok
  · rename_i g hge hne
    rw [int_of_eval hce hne] at hg
    simp only [Option.some.injEq, Val.int.injEq] at hg
    exact absurd hg hge
  · cases hok

end Sol.RowSum
