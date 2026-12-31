import Sol.Tc.GemmCtaV

/-! # The GEMM's fixed launch and the soundness of its constant environment

The kernel summary `E`, the one launch the trace is for (`FixedLaunch`: 128 threads, one CTA, the
parameters `pval`), and from it: the constant environments `ceL`/`ceT` agree with the valuation, the
register map `rmR` keeps what registers read, and the branch decisions `decAll` are sound
(`hdec_ok`). -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.Tc.GemmLaunch
open Sol.Tc.GemmRun Sol.Tc.GemmEnv Sol.Tc.SymTc Sol.Tc.GemmPos

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- A term that uses every integer parameter as an integer, so that `E` marks them as integer
parameters. -/
def paramSum : SymTerm :=
  let pv (off : Nat) (w : Width) : SymTerm := .var (.param off w)
  ps.foldr (fun p acc => .app2 (.ibin .add ⟨.b, .w64⟩) (pv p.1 p.2.1) acc) (.const 0)

def E : KernelSummary :=
  { ntid := 128, params := ps.map (fun p => (p.1, p.2.1)),
    writes := [{ (default : WriteSummary) with guard := paramSum }] }

theorem hpsE : ParamSpecsValid E ps := paramSpecsValid_of_check (by decide)

/-- The launch the trace is for. -/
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

theorem mem_lanes {i : Nat} (hi : i < 128) : i ∈ lanes := List.mem_range.mpr hi

/-! ## The constant environment -/

section Env
variable {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
include hF

set_option maxRecDepth 20000 in
theorem ceT_sound (i : Fin 128) : ConcSound (ceT i.val) (envV L M₀ c i) M₀ := by
  have hc : c.val = 0 := by have h1 := nctaid_size hF; have := c.isLt; omega
  refine ⟨fun x z h => ?_, fun a w z h => by simp [ceT, ceL] at h⟩
  unfold ceT at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    exact envV_tid L M₀ c i
  · unfold ceL at h
    split at h
    all_goals first
      | (cases h; done)
      | (rename_i s _; split_ifs at h with hs
         · simp only [Option.some.injEq] at h; subst h; subst hs; exact envV_shfl L M₀ c i)
      | (rw [envV_nonwarp L M₀ c i _ (by intros; simp)]; simp only [gridEnvV, threadEnv]; exact hF.param _ _ _ h)
      | (simp only [Option.some.injEq] at h; subst h
         rw [envV_nonwarp L M₀ c i _ (by intros; simp)]
         simp [gridEnvV, threadEnv, Dim3.pos, hF.nctaid, hc, Launch.sreg])

end Env

theorem ceL_sub {t : Nat} {x : Var} {z : ℤ} (h : ceL x = some z) : ceT t x = some z := by
  unfold ceT; split
  · simp [ceL] at h
  · exact h

theorem int_of_eval {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat}
    (hce : ConcSound (ceT i) envV M₀) {t : SymTerm} {z : ℤ} (h : t.eval (ceT i) = some z) :
    t.evalVal envV M₀ = some (.int z) := SymTerm.evalVal_of_eval M₀ hce.var hce.cell t h

theorem uniConst_sound {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat} (hi : i < 128)
    (hce : ConcSound (ceT i) envV M₀) : Sol.RegMapSound uniConst envV M₀ := by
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
        exact Sol.readsVal_const_of_eval hr (SymTerm.evalVal_of_eval M₀ hce.var hce.cell t hzi)
      · exact hr
    · exact hr

theorem rmR_sound {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat} (hi : i < 128)
    (hce : ConcSound (ceT i) envV M₀) : Sol.RegMapSound rmR envV M₀ := by
  have h1 : ConcSound ceL envV M₀ :=
    ⟨fun x z h => hce.var x z (ceL_sub h), fun a w z h => by simp [ceL] at h⟩
  exact Sol.regMapSound_comp (Sol.regMapSound_concTerm h1) (uniConst_sound hi hce)

theorem decAll_sound {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat} (hi : i < 128)
    (hce : ConcSound (ceT i) envV M₀) :
    ∀ g b, decAll g = some b → g.evalVal envV M₀ = some (.int (if b then 1 else 0)) := by
  intro g b h
  unfold decAll at h
  cases hb0 : decOf 0 g with
  | none => rw [hb0] at h; cases h
  | some b0 =>
    rw [hb0] at h
    simp only at h
    split_ifs at h with hall
    simp only [Option.some.injEq] at h; subst h
    have hi' := List.all_eq_true.mp hall i (mem_lanes hi)
    simp only [beq_iff_eq] at hi'
    unfold decOf at hb0
    split at hb0
    · rename_i hv; simp only [Option.some.injEq] at hb0; subst hb0
      exact (int_of_eval hce (by rw [hi', hv])).trans (by simp)
    · rename_i hv; simp only [Option.some.injEq] at hb0; subst hb0
      exact (int_of_eval hce (by rw [hi', hv])).trans (by simp)
    · cases hb0

/-- The branch decisions are sound for the valuation (`hdec`). -/
theorem hdec_ok {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin 128) :
    ∀ g b, decAll g = some b → g.evalVal (envV L M₀ c i) M₀ = some (.int (if b then 1 else 0)) :=
  decAll_sound i.isLt (ceT_sound hF M₀ c i)

theorem hce_ok {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin 128) :
    Sol.RegMapSound rmR (envV L M₀ c i) M₀ :=
  rmR_sound i.isLt (ceT_sound hF M₀ c i)

end Sol.Tc.GemmLaunch
