import Sol.Tc.PathExecT

/-! # A larger read footprint

`SymStmtT` holds for any read footprint that contains the one it was derived with. -/

namespace Sol.Tc.SymTc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem SymStmtT.mono_R {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R R' : Nat → Width → Prop} {K : Nat → Option Nat} (hRR : ∀ a w, R a w → R' a w)
    {r r₁ : SymRegs} {s : Stmt} {ws : List SymGlobalWrite} {e : Bool}
    (h : SymStmtT L tid envV M₀ R K r s r₁ ws e) : SymStmtT L tid envV M₀ R' K r s r₁ ws e := by
  induction h with
  | skip r => exact .skip r
  | instr_pure h1 h2 h3 h4 h5 h6 h7 h8 hs =>
    exact .instr_pure h1 h2 h3 h4 h5 h6 h7 h8
      (fun th th' sh sh' a1 a2 a3 a4 a5 => hs th th' sh sh' a1 a2 a3 (fun a w hr => a4 a w (hRR a w hr)) a5)
  | instr_shfl h1 h2 h3 => exact .instr_shfl h1 h2 h3
  | instr_ldsh h1 h2 h3 => exact .instr_ldsh h1 h2 h3
  | instr_stsh h1 h2 h3 h4 => exact .instr_stsh h1 h2 h3 h4
  | instr_ldvsh h1 h2 h3 => exact .instr_ldvsh h1 h2 h3
  | instr_stshw h1 h2 h3 h4 => exact .instr_stshw h1 h2 h3 h4
  | instr_bar h1 h2 => exact .instr_bar h1 h2
  | instr_ldm h1 h2 h3 h4 => exact .instr_ldm h1 h2 h3 h4
  | instr_mma h1 h2 h3 h4 h5 h6 => exact .instr_mma h1 h2 h3 h4 h5 h6
  | instr_cpa h1 h2 h3 h4 h5 h6 hf =>
    exact .instr_cpa h1 h2 h3 h4 h5 h6 (fun th p a1 a2 a3 a4 z a5 j a6 => hRR _ _ (hf th p a1 a2 a3 a4 z a5 j a6))
  | instr_ret h1 => exact .instr_ret h1
  | instr_st h1 h2 h3 h4 h5 => exact .instr_st h1 h2 h3 h4 h5
  | instr_st8 h1 h2 h3 h4 h5 => exact .instr_st8 h1 h2 h3 h4 h5
  | instr_stv h1 h2 h3 h4 h5 => exact .instr_stv h1 h2 h3 h4 h5
  | seq hx _ _ ih1 ih2 => exact .seq hx ih1 ih2
  | ite_true ht _ ih => exact .ite_true ht ih
  | ite_false hf _ ih => exact .ite_false hf ih
  | ite_merge h1 h2 h3 h4 h5 h6 _ _ ih1 ih2 => exact .ite_merge h1 h2 h3 h4 h5 h6 ih1 ih2
  | doWhile_base hf _ ih => exact .doWhile_base hf ih
  | doWhile_step ht _ _ ih1 ih2 => exact .doWhile_step ht ih1 ih2
  | weaken hb hp _ ih => exact .weaken hb hp ih

end Sol.Tc.SymTc
