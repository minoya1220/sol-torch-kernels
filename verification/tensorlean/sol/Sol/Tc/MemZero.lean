import Sol.Tc.MemWin

/-! # A zero-filled 16-byte chunk

A copy with source size 0 leaves its 16-byte chunk as zero bytes (`Mem.zero`): each 16-bit load
there reads the integer 0 (`load_zero16`), and windows apart from it are untouched
(`zero_win_out`). -/

namespace Sol.Tc.MemWin
open PtxSem.Semantics

variable {𝕜 : Type}

theorem zero_fold_rd (base : Mem 𝕜) (a : Nat) : ∀ N (y : Nat),
    ((List.range N).foldl (fun m k => m.wr (a + k) (some ⟨.w8, .int 0⟩)) base).rd y =
      if a ≤ y ∧ y < a + N then some ⟨.w8, .int 0⟩ else base.rd y := by
  intro N
  induction N with
  | zero => intro y; simp
  | succ N ih =>
    intro y
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hy : a + N = y
    · subst hy; rw [Mem.rd_wr_eq]; simp
    · rw [Mem.rd_wr_ne _ _ hy, ih y]
      by_cases h1 : a ≤ y ∧ y < a + N
      · simp [h1, show a ≤ y ∧ y < a + (N + 1) by omega]
      · simp only [h1, if_false]
        rw [if_neg (by omega)]

theorem zero_rd (m : Mem 𝕜) (a n y : Nat) :
    (m.zero a n).rd y = if a ≤ y ∧ y < a + n then some ⟨.w8, .int 0⟩ else (m.clear a n).rd y :=
  zero_fold_rd _ a n y

/-- Every 16-bit load inside a zero-filled chunk reads 0. -/
theorem load_zero16 (m : Mem 𝕜) (b : Nat) {c : Nat} (hc : c < 8) :
    (m.zero b 16).load (b + 2 * c) .w16 = some (.int 0) := by
  have h0 : (m.zero b 16).rd (b + 2 * c) = some ⟨.w8, .int 0⟩ := by rw [zero_rd]; simp; omega
  have h1 : (m.zero b 16).rd (b + 2 * c + 1) = some ⟨.w8, .int 0⟩ := by rw [zero_rd]; simp; omega
  simp only [Mem.load, MemRead.load, MemRead.cellAt?, Mem.memRead_rd, h0]
  simp [MemRead.zeroAt, MemRead.zeroAt.go, Mem.memRead_rd, h0, h1, Width.bytes]

/-- A zero-filled chunk leaves windows apart from it. -/
theorem zero_win_out (m : Mem 𝕜) {a b : Nat} (h : b + 16 ≤ a ∨ a + 16 ≤ b) : WinEq (m.zero a 16) b m b := by
  intro k hk
  have : fitAt (m.zero a 16) b k = fitAt (m.clear a 16) b k := by
    simp only [fitAt, zero_rd, show ¬ (a ≤ b + k ∧ b + k < a + 16) by omega, if_false]
  rw [this]
  exact clear_win m (by omega) k hk

end Sol.Tc.MemWin
