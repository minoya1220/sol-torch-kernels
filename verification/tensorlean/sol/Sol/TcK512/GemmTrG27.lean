import Sol.TcK512.GemmTrG27B

/-! Kernel-checked last stretch of the GEMM's trace: steps 5400 to 5588, to a state with nothing left
to run, put together from its two halves (`GemmTrG27A`, `GemmTrG27B`). -/

namespace Sol.TcK512.GemmRunG
open Sol.Tc.SymTc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert

set_option maxRecDepth 100000

/-- Two checked stretches, one after the other, make one. -/
theorem stretchTabOK_append {α : Type} [DecidableEq α] {B : Stmt}
    {iexec : PureRegs → GInstr → Option PureExecResult} {dec : SymTerm → Option Bool} {info : CSt → α}
    {m : Nat} {c : CSt} {t' : List α} :
    ∀ {n : Nat} {a b : CSt} {t : List α}, stretchTabOK B iexec dec info n a b t = true →
      stretchTabOK B iexec dec info m b c t' = true → stretchTabOK B iexec dec info (n + m) a c (t ++ t') = true
  | 0, a, b, t, h1, h2 => by
    simp only [stretchTabOK, Bool.and_eq_true, List.isEmpty_iff] at h1
    obtain ⟨h1, rfl⟩ := h1
    rw [cstEq_eq h1, Nat.zero_add, List.nil_append]; exact h2
  | n + 1, a, b, t, h1, h2 => by
    rw [Nat.succ_add]
    unfold stretchTabOK at h1 ⊢
    split at h1
    · next x tab' a' r hct =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨hx, hrest⟩ := h1
      simp only [List.cons_append, hct, hx, decide_true, Bool.true_and]
      exact stretchTabOK_append hrest h2
    · cases h1

set_option maxHeartbeats 0 in
theorem tab27_eq : tab 27 = tab27aG ++ tab27bG := by decide +kernel

theorem stretch_27 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 188 (ck 27) cEndLG (tab 27) = true ∧
    cEndLG.fr = [] :=
  ⟨by rw [tab27_eq, show 188 = 94 + 94 by rfl]; exact stretchTabOK_append stretch_27a stretch_27b.1, stretch_27b.2⟩

set_option maxHeartbeats 0 in
theorem ck_zero : cstEq (ck 0) cs0 = true := by decide +kernel

end Sol.TcK512.GemmRunG
