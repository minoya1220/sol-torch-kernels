import Sol.TcAnyM.CVQ

/-! # The coverage test, eight rows at a time -/

namespace Sol.TcAnyM.ThreadM

def coverRows (l : List Nat) (lo k : Nat) : Bool :=
  (List.range' lo k).all fun r => (List.range 32).all fun c2 => l.contains (64 * r + 2 * c2)

theorem cover_of_rows {l : List Nat} (h : ∀ b < 8, coverRows l (8 * b) 8 = true) : coverOK l = true := by
  simp only [coverOK, List.all_eq_true, List.mem_range]
  intro r hr c2 hc
  have hb := h (r / 8) (by omega)
  simp only [coverRows, List.all_eq_true, List.mem_range'_1, List.mem_range] at hb
  exact hb r ⟨by omega, by omega⟩ c2 hc

end Sol.TcAnyM.ThreadM
