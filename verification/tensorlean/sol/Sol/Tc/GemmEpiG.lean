import Sol.Tc.GemmInvG
import Sol.Tc.StCell

/-! # The epilogue's stores keep their cells

A thread step keeps `EpiOK`: an epilogue store (`st.shared.b64`) leaves its 64-bit cell at the
address and with the value the valuation gives it, and moves no other store's cell, given that the
valuation's store addresses are 8-aligned and 8 bytes apart (`epi_thread`). -/

namespace Sol.Tc.GemmEpiG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG Sol.Tc.MemWin
open Sol.Tc.Gemm (body flat)
open Checks

variable [GK] [Checks]

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem symStmtT_stshw_inv {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R_env : Nat → Width → Prop} {K : Nat → Option Nat} {r r₁ : SymRegs} {g : GInstr}
    {ws : List SymGlobalWrite} {e : Bool}
    {t : ITy} {w : Width} {a : Address Space.shared.addrTy} {v : Operand (.bits w)}
    (hs : SymStmtT L tid envV M₀ R_env K r (.instr g) r₁ ws e) (hg : g.instr = .st .shared t w a v) :
    (∀ (th : Thread 𝕜) (p : Nat), r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addrIn? .shared a = some p → envV (.warpValue g.site 3 1) = some (.int p)) ∧
      (r.opnd v).evalVal envV M₀ = envV (.warpValue g.site 3 0) := by
  generalize hS : Stmt.instr g = S at hs
  induction hs with
  | instr_pure _ _ _ hnst => cases hS; exact absurd hg (hnst _ _ _ _)
  | instr_stsh hgi hguard haddr hval =>
    cases hS; rw [hg] at hgi; cases hgi; exact ⟨haddr, hval⟩
  | instr_stshw hgi hguard haddr hval =>
    cases hS; rw [hg] at hgi; cases hgi; exact ⟨haddr, hval⟩
  | weaken hbase hpost _ ih => exact ih hS
  | instr_shfl hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_bar hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ldsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ldvsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ldm hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_mma hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_cpa hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ret hret => cases hS; rw [hg] at hret; cases hret
  | instr_st hgi hsp => cases hS; rw [hg] at hgi; cases hgi; rcases hsp with h | h <;> cases h
  | instr_st8 hgi hsp => cases hS; rw [hg] at hgi; cases hgi; rcases hsp with h | h <;> cases h
  | instr_stv hgi => cases hS; rw [hg] at hgi; cases hgi
  | skip => cases hS
  | seq => cases hS
  | ite_true => cases hS
  | ite_false => cases hS
  | ite_merge => cases hS
  | doWhile_base => cases hS
  | doWhile_step => cases hS

theorem exec_stshw_store {L : Launch 𝕜} {tid : Nat} {t : ITy} {w : Width} {a : Address Space.shared.addrTy}
    {v : Operand (.bits w)} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : exec L tid (.st .shared t w a v) th sh = .next th' sh') :
    ∃ p q x, th.addrIn? .shared a = some p ∧ L.placeOf tid .shared p t.width.bytes = some q ∧
      Val.chop w t.width (th.eval v) = some x ∧ sh'.shared = sh.shared.store q t.width x := by
  cases hp : th.addrIn? .shared a with
  | none => simp [exec, hp] at h
  | some p =>
    cases hq : L.placeOf tid .shared p t.width.bytes with
    | none => simp [exec, hp, hq, withSome] at h
    | some q =>
      cases hx : Val.chop w t.width (th.eval v) with
      | none =>
        simp [exec, hp, hq, hx, withSome, Launch.spaceAt] at h
        split_ifs at h
      | some x =>
        cases hw : sh.write .shared q t.width x with
        | none =>
          simp [exec, hp, hq, hx, hw, withSome, Launch.spaceAt] at h
          split_ifs at h
        | some sh2 =>
          simp [exec, hp, hq, hx, hw, withSome, Launch.spaceAt] at h
          split_ifs at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [CTAShared.write, CTAShared.store, Option.some.injEq] at hw
          subst hw
          exact ⟨p, q, x, rfl, hq, rfl, rfl⟩

theorem chop64 (v : Val 𝕜) : Val.chop .w64 .w64 v = some v := by
  simp [Val.chop, Width.halves, Width.bits]

theorem stOK_ok : stOK = true := by decide +kernel

theorem st_w64 {g : GInstr} (hm : g ∈ flat body) {t : ITy} {w : Width} {a : Address Space.shared.addrTy}
    {v : Operand (.bits w)} (hg : g.instr = .st .shared t w a v) : t.width = .w64 ∧ w = .w64 := by
  have := List.all_eq_true.mp stOK_ok g hm
  rw [hg] at this
  simpa using this

theorem kd_stsh {i : Instr} (h : kdOf i = .stsh) :
    ∃ t w a v, i = .st .shared t w a v := by
  unfold kdOf at h
  split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h

end Sol.Tc.GemmEpiG
