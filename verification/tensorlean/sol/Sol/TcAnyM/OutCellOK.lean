import Sol.TcAnyM.OutCell9
import Sol.TcAnyM.OutCell10
import Sol.TcAnyM.OutCell11

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyM
open PtxSem.Semantics PtxSem.Symbolic

theorem cell_of {T0 : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) : cellB (stwOf T0) = true := by
  rcases hT0 with rfl | rfl | rfl
  · exact cell9
  · exact cell10
  · exact cell11

theorem cpCell_of {T0 s : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) {A V0 : SymTerm} {q : PackTy} {p1 p2 : CP}
    (h0 : (stwOf T0).lookup s = some (A, V0)) (hr : readV V0 = some (q, p1, p2)) :
    cpCellOK p1 = true ∧ cpCellOK p2 = true := by
  have h := List.all_eq_true.mp (cell_of hT0) _ (lookup_memQ h0)
  simp only [hr, Bool.and_eq_true] at h
  exact h

end Sol.TcAnyM.ThreadM
