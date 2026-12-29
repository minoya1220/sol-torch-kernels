import Sol.TcK512.GemmOutTabG

/-! The output check by smaller thread ranges: at K = 512 each output's add tree has 32 leaves, and
one check of 16 threads does not fit in 15 GB. `outPart_of` puts four checks of 4 threads together. -/

namespace Sol.TcK512.GemmOutG
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.TcK512.GemmRunG Sol.TcK512.GemmAddrG Sol.TcK512.GemmEnvG Sol.TcK512.GemmInvG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert
open Sol.TcK512.GemmFragG Sol.TcK512.GemmGridG Sol.TcK512.GemmEpiTabG
open Sol.Tc.Poly (pev eval sub add scale mul atom const)

/-- The output check for threads `[t0, t0 + n)`. -/
def outPartS (t0 n : Nat) : Bool := wrLitG.all fun (ad, v) => match valVars v with
  | some ((s1, m1), (s2, m2)) => (List.range' t0 n).all fun t => match pev (CT t) ad with
    | some p =>
      let rc := decRC p
      Sol.Tc.Poly.sub p (outP rc.1 rc.2) == [] && decide (rc.1 < 64) && rc.2 % 2 == 0 &&
        cellOK t s1 m1 rc.1 rc.2 && cellOK t s2 m2 rc.1 (rc.2 + 1) &&
        decide (749 ≤ s1 ∧ s1 < 757 ∧ 2 ≤ m1 ∧ m1 < 6 ∧ 749 ≤ s2 ∧ s2 < 757 ∧ 2 ≤ m2 ∧ m2 < 6)
    | none => false
  | none => false

theorem outPart_of {a : Nat} (h : ∀ j < 4, outPartS (16 * a + 4 * j) 4 = true) : outPart a = true := by
  unfold outPart
  refine List.all_eq_true.mpr fun x hx => ?_
  obtain ⟨ad, v⟩ := x
  have H : ∀ j < 4, _ := fun j hj => List.all_eq_true.mp (h j hj) (ad, v) hx
  dsimp only at H ⊢
  rcases hv : valVars v with _ | ⟨⟨s1, m1⟩, ⟨s2, m2⟩⟩
  · have := H 0 (by omega)
    rw [hv] at this
    exact this
  · rw [hv] at H
    dsimp only at H ⊢
    refine List.all_eq_true.mpr fun t ht => ?_
    obtain ⟨h1, h2⟩ := List.mem_range'_1.mp ht
    have hj : (t - 16 * a) / 4 < 4 := by omega
    exact List.all_eq_true.mp (H _ hj) t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end Sol.TcK512.GemmOutG
