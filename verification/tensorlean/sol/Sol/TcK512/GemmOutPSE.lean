import Sol.TcK512.GemmOutTabE

/-! The edge output check by smaller thread ranges (see `GemmOutPS`). -/

namespace Sol.TcK512.GemmOutE
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.TcK512.GemmRunE Sol.TcK512.GemmGridE
open Sol.TcK512.GemmOutG (cellOK valVars)
open Sol.Tc.Poly (Poly pev eval sub add scale mul atom const)
open PtxSem.Symbolic.GridSoundVal (SymGlobalWrite)

/-- The edge output check for threads `[t0, t0 + n)`. -/
def outPartES (t0 n : Nat) : Bool :=
  (List.range' t0 n).all fun t => (List.range 4).all fun b => (wb.getD b []).all (wOK t b)

theorem outPartE_of {a : Nat} (h : ∀ j < 4, outPartES (16 * a + 4 * j) 4 = true) : outPartE a = true := by
  unfold outPartE
  refine List.all_eq_true.mpr fun t ht => ?_
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp ht
  have hj : (t - 16 * a) / 4 < 4 := by omega
  exact List.all_eq_true.mp (h _ hj) t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end Sol.TcK512.GemmOutE
