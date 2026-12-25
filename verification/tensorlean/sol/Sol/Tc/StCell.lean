import Sol.Tc.MemWin

/-! # A 64-bit store's cell

What a 64-bit store at an 8-aligned address `a` leaves in memory: its cell at `a`, no cell starting
inside it, and every other 8-aligned cell as it was, except the halves of a 128-bit pair cell it
splits; it writes no 128-bit cell. -/

namespace Sol.Tc.MemWin
open PtxSem.Semantics

variable {𝕜 : Type}

theorem split_cases (m : Mem 𝕜) (a : Nat) :
    ((∀ lo hi, m.rd (a - a % 16) ≠ some ⟨.w128, .pair lo hi⟩) ∧ m.splitPair a .w64 = m) ∨
    ∃ lo hi, m.rd (a - a % 16) = some ⟨.w128, .pair lo hi⟩ ∧
      m.splitPair a .w64 = (m.wr (a - a % 16) (some ⟨.w64, lo⟩)).wr (a - a % 16 + 8) (some ⟨.w64, hi⟩) := by
  have hb : (16 : Nat) = Width.bytes .w128 := rfl
  unfold Mem.splitPair
  simp only [Width.double?]
  rw [← hb]
  rcases hr : m.rd (a - a % 16) with _ | ⟨d', v⟩
  · left; exact ⟨fun lo hi h => (by cases h), rfl⟩
  · cases v with
    | pair lo hi =>
      by_cases hd : d' = .w128
      · subst hd; right; exact ⟨lo, hi, rfl, by simp [Width.bytes]⟩
      · left; refine ⟨fun lo' hi' h => ?_, (by simp [hd])⟩
        cases h; exact hd rfl
    | int _ => left; exact ⟨fun lo hi h => (by cases h), rfl⟩
    | num _ _ => left; exact ⟨fun lo hi h => (by cases h), rfl⟩

theorem store_eq (m : Mem 𝕜) (a : Nat) (v : Val 𝕜) :
    m.store a .w64 v = ((m.splitPair a .w64).clear a 8).wr a (some ⟨.w64, v⟩) := rfl

theorem store_self (m : Mem 𝕜) (a : Nat) (v : Val 𝕜) : (m.store a .w64 v).rd a = some ⟨.w64, v⟩ := by
  rw [store_eq, Mem.rd_wr_eq]

/-- No cell starts inside the stored one. -/
theorem store_near (m : Mem 𝕜) (a : Nat) (v : Val 𝕜) {k : Nat} (h0 : 0 < k) (h8 : k < 8) :
    (m.store a .w64 v).rd (a + k) = none := by
  rw [store_eq, Mem.rd_wr_ne _ _ (show a ≠ a + k by omega)]
  rcases hs : (m.splitPair a .w64).rd (a + k) with _ | c
  · rcases clear_rd_keep (m.splitPair a .w64) a 8 (a + k) with h | ⟨c, hc, -, h⟩
    · rw [h, hs]
    · exact h
  · exact clear_rd_none _ ⟨k + 7, by omega, by omega⟩ ⟨c, hs, by rw [overlaps_iff]; have := c.w.bytes_pos; omega⟩

/-- A place not 8-aligned with no cell keeps none. -/
theorem store_none (m : Mem 𝕜) {a z : Nat} (v : Val 𝕜) (ha : a % 8 = 0) (hz : z % 8 ≠ 0) (hn : m.rd z = none) :
    (m.store a .w64 v).rd z = none := by
  rw [store_eq, Mem.rd_wr_ne _ _ (show a ≠ z by omega)]
  have hsp : (m.splitPair a .w64).rd z = none := by
    rcases split_cases m a with ⟨-, h⟩ | ⟨lo, hi, -, h⟩
    · rw [h, hn]
    · rw [h, Mem.rd_wr_ne _ _ (show a - a % 16 + 8 ≠ z by omega), Mem.rd_wr_ne _ _ (show a - a % 16 ≠ z by omega), hn]
  rcases clear_rd_keep (m.splitPair a .w64) a 8 z with h | ⟨c, hc, -, h⟩
  · rw [h, hsp]
  · exact h

/-- Another 8-aligned place, outside the stored cell, keeps its cell, unless it is a half of a
128-bit pair cell the store splits. -/
theorem store_other (m : Mem 𝕜) {a y : Nat} (v : Val 𝕜) (ha : a % 8 = 0) (hy : y % 8 = 0)
    (hd : y + 8 ≤ a ∨ a + 8 ≤ y)
    (hsp : (∀ lo hi, m.rd (a - a % 16) ≠ some ⟨.w128, .pair lo hi⟩) ∨ (y ≠ a - a % 16 ∧ y ≠ a - a % 16 + 8)) :
    (m.store a .w64 v).rd y = m.rd y := by
  rw [store_eq, Mem.rd_wr_ne _ _ (show a ≠ y by omega)]
  have hs : (m.splitPair a .w64).rd y = m.rd y := by
    rcases split_cases m a with ⟨-, h⟩ | ⟨lo, hi, hr, h⟩
    · rw [h]
    · rcases hsp with h' | ⟨h1, h2⟩
      · exact absurd hr (h' lo hi)
      · rw [h, Mem.rd_wr_ne _ _ (Ne.symm h2), Mem.rd_wr_ne _ _ (Ne.symm h1)]
  rw [clear_eq, clear_rd, hs]
  rw [if_neg]
  rintro ⟨⟨k, hk, he⟩, c, hc, ho⟩
  rw [overlaps_iff] at ho
  omega

/-- The store writes no 128-bit cell. -/
theorem store_no128 (m : Mem 𝕜) {a z : Nat} (v : Val 𝕜) {x : Val 𝕜}
    (h : (m.store a .w64 v).rd z = some ⟨.w128, x⟩) : m.rd z = some ⟨.w128, x⟩ := by
  rw [store_eq] at h
  by_cases hza : z = a
  · subst hza; rw [Mem.rd_wr_eq] at h; cases h
  rw [Mem.rd_wr_ne _ _ (Ne.symm hza)] at h
  have hc : (m.splitPair a .w64).rd z = some ⟨.w128, x⟩ := by
    rcases clear_rd_keep (m.splitPair a .w64) a 8 z with h' | ⟨c, -, -, h'⟩
    · rw [← h', h]
    · rw [h'] at h; cases h
  rcases split_cases m a with ⟨-, h2⟩ | ⟨lo, hi, -, h2⟩
  · rw [h2] at hc; exact hc
  · rw [h2] at hc
    by_cases h8 : z = a - a % 16 + 8
    · subst h8; rw [Mem.rd_wr_eq] at hc; cases hc
    rw [Mem.rd_wr_ne _ _ (Ne.symm h8)] at hc
    by_cases h0 : z = a - a % 16
    · subst h0; rw [Mem.rd_wr_eq] at hc; cases hc
    rw [Mem.rd_wr_ne _ _ (Ne.symm h0)] at hc
    exact hc

/-- After a store at `a` with `a % 16 = 8`, the cell 8 bytes below is no 128-bit pair. -/
theorem store_below (m : Mem 𝕜) {a : Nat} (v : Val 𝕜) (ha : a % 16 = 8) (lo hi : Val 𝕜) :
    (m.store a .w64 v).rd (a - 8) ≠ some ⟨.w128, .pair lo hi⟩ := by
  have hb : a - a % 16 = a - 8 := by omega
  rw [store_eq, Mem.rd_wr_ne _ _ (show a ≠ a - 8 by omega)]
  have hcl : ((m.splitPair a .w64).clear a 8).rd (a - 8) = (m.splitPair a .w64).rd (a - 8) := by
    rw [clear_eq, clear_rd, if_neg]
    rintro ⟨⟨k, hk, he⟩, -⟩
    omega
  rw [hcl]
  rcases split_cases m a with ⟨hn, h⟩ | ⟨lo', hi', -, h⟩
  · rw [h]; rw [hb] at hn; exact hn lo hi
  · rw [h, hb, Mem.rd_wr_ne _ _ (show a - 8 + 8 ≠ a - 8 by omega), Mem.rd_wr_eq]
    intro he; cases he

end Sol.Tc.MemWin
