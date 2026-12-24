import PtxSem.Semantics.Memory

/-! # Loads inside a 16-byte window

A load of at most 16 bytes inside a 16-byte-aligned window reads only the cells that start in the
window and end in it. So two memories whose windows hold the same such cells load the same values
there; a 16-byte copy gives its destination window the source window's cells; and writes outside a
window leave its loads as they are. -/

namespace Sol.Tc.MemWin
open PtxSem.Semantics

variable {𝕜 : Type}

/-- The cell at offset `k` of the 16-byte window at `b`, if it ends inside the window. -/
def fitAt (m : Mem 𝕜) (b k : Nat) : Option (Cell 𝕜) :=
  match m.rd (b + k) with
  | some c => if k + c.w.bytes ≤ 16 then some c else none
  | none => none

/-- The windows at `b₁` of `m₁` and at `b₂` of `m₂` hold the same cells. -/
def WinEq (m₁ : Mem 𝕜) (b₁ : Nat) (m₂ : Mem 𝕜) (b₂ : Nat) : Prop :=
  ∀ k, k < 16 → fitAt m₁ b₁ k = fitAt m₂ b₂ k

theorem WinEq.symm {m₁ m₂ : Mem 𝕜} {b₁ b₂ : Nat} (h : WinEq m₁ b₁ m₂ b₂) : WinEq m₂ b₂ m₁ b₁ :=
  fun k hk => (h k hk).symm

theorem WinEq.trans {m₁ m₂ m₃ : Mem 𝕜} {b₁ b₂ b₃ : Nat} (h : WinEq m₁ b₁ m₂ b₂) (h' : WinEq m₂ b₂ m₃ b₃) :
    WinEq m₁ b₁ m₃ b₃ :=
  fun k hk => (h k hk).trans (h' k hk)

theorem cellAt_win {m₁ m₂ : Mem 𝕜} {b₁ b₂ : Nat} (h : WinEq m₁ b₁ m₂ b₂) {y : Nat} {w : Width}
    (hy : y + w.bytes ≤ 16) : m₁.cellAt? (b₁ + y) w = m₂.cellAt? (b₂ + y) w := by
  have hw := w.bytes_pos
  have := h y (by omega)
  simp only [fitAt] at this
  simp only [Mem.cellAt?, MemRead.cellAt?, Mem.memRead_rd]
  rcases h1 : m₁.rd (b₁ + y) with _ | c1 <;> rcases h2 : m₂.rd (b₂ + y) with _ | c2 <;>
    simp only [h1, h2] at this ⊢ <;> split_ifs at this ⊢ <;> simp_all <;> omega


theorem zeroGo_win {m₁ m₂ : Mem 𝕜} {b₁ b₂ : Nat} (h : WinEq m₁ b₁ m₂ b₂) {x n : Nat} (hx : x + n ≤ 16) :
    ∀ fuel k, MemRead.zeroAt.go m₁ (b₁ + x) n fuel k = MemRead.zeroAt.go m₂ (b₂ + x) n fuel k := by
  intro fuel
  induction fuel with
  | zero => intro k; simp [MemRead.zeroAt.go]
  | succ fuel ih =>
    intro k
    simp only [MemRead.zeroAt.go]
    split_ifs with hk
    · rfl
    · have hk' : k < n := Nat.lt_of_not_le hk
      have := h (x + k) (by omega)
      simp only [fitAt] at this
      rw [show b₁ + x + k = b₁ + (x + k) by omega, show b₂ + x + k = b₂ + (x + k) by omega]
      simp only [Mem.memRead_rd]
      rcases h1 : m₁.rd (b₁ + (x + k)) with _ | ⟨cw1, v1⟩ <;>
        rcases h2 : m₂.rd (b₂ + (x + k)) with _ | ⟨cw2, v2⟩ <;>
        simp only [h1, h2] at this ⊢
      all_goals (split_ifs at this <;> (repeat' split) <;> simp_all)
      all_goals first
        | (intro hh; exfalso; omega)
        | (rw [Bool.eq_iff_iff]; constructor <;> intro hh <;>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hh <;> exfalso <;> omega)


theorem loadParts_win {m₁ m₂ : Mem 𝕜} {b₁ b₂ : Nat} (h : WinEq m₁ b₁ m₂ b₂) :
    ∀ fuel x (w : Width), x + w.bytes ≤ 16 →
      MemRead.loadParts m₁ fuel (b₁ + x) w = MemRead.loadParts m₂ fuel (b₂ + x) w := by
  intro fuel
  induction fuel with
  | zero => intro x w _; simp [MemRead.loadParts]
  | succ fuel ih =>
    intro x w hx
    cases w with
    | w8 => simp [MemRead.loadParts, Width.half?]
    | w16 | w32 | w64 | w128 =>
      simp only [MemRead.loadParts, Width.half?, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      simp only [Width.bytes] at hx
      have hc := fun y w hy => cellAt_win (m₁ := m₁) (m₂ := m₂) h (y := y) (w := w) hy
      simp only [Mem.cellAt?] at hc
      simp (disch := simp only [Width.bytes]; omega) only [Nat.add_assoc, hc, ih]


theorem bytes_mod (c : Width) {b : Nat} (hb : b % 16 = 0) (x : Nat) : (b + x) % c.bytes = x % c.bytes := by
  cases c <;> simp only [Width.bytes] <;> omega

theorem base_off (c : Width) {b : Nat} (hb : b % 16 = 0) (x : Nat) :
    b + x - (b + x) % c.bytes = b + (x - x % c.bytes) := by
  cases c <;> simp only [Width.bytes] <;> omega

theorem off_fit (c : Width) {x : Nat} (hx : x < 16) : x - x % c.bytes + c.bytes ≤ 16 := by
  cases c <;> simp only [Width.bytes] <;> omega

/-- Two windows with the same cells load the same values in them. -/
theorem load_win {m₁ m₂ : Mem 𝕜} {b₁ b₂ : Nat} (h : WinEq m₁ b₁ m₂ b₂) (hb₁ : b₁ % 16 = 0)
    (hb₂ : b₂ % 16 = 0) {x : Nat} {w : Width} (hx : x + w.bytes ≤ 16) :
    m₁.load (b₁ + x) w = m₂.load (b₂ + x) w := by
  have hw := w.bytes_pos
  have hc := fun y w hy => cellAt_win (m₁ := m₁) (m₂ := m₂) h (y := y) (w := w) hy
  simp only [Mem.cellAt?] at hc
  have hz : MemRead.zeroAt m₁ (b₁ + x) w.bytes = MemRead.zeroAt m₂ (b₂ + x) w.bytes := by
    simp only [MemRead.zeroAt]; exact zeroGo_win h hx _ _
  have hwide : (w.wider.findSome? fun (p : Nat × Width) =>
      if (b₁ + x) % p.2.bytes % w.bytes = 0 then
        (MemRead.cellAt? m₁ (b₁ + x - (b₁ + x) % p.2.bytes) p.2).bind fun v =>
          Val.partAt p.1 ((b₁ + x) % p.2.bytes / w.bytes) v <|> Val.intSliceAt p.1 p.2 w ((b₁ + x) % p.2.bytes / w.bytes) v
      else none) =
    (w.wider.findSome? fun (p : Nat × Width) =>
      if (b₂ + x) % p.2.bytes % w.bytes = 0 then
        (MemRead.cellAt? m₂ (b₂ + x - (b₂ + x) % p.2.bytes) p.2).bind fun v =>
          Val.partAt p.1 ((b₂ + x) % p.2.bytes / w.bytes) v <|> Val.intSliceAt p.1 p.2 w ((b₂ + x) % p.2.bytes / w.bytes) v
      else none) := by
    have hx16 : x < 16 := by omega
    congr 1
    funext ⟨d, c⟩
    simp only [base_off c hb₁, base_off c hb₂]
    simp only [bytes_mod c hb₁, bytes_mod c hb₂, hc (x - x % c.bytes) c (off_fit c hx16)]
  unfold Mem.load MemRead.load
  rw [hc x w hx, hz, loadParts_win h 4 x w hx]
  simp only at hwide ⊢
  rw [hwide]
  congr 2
  cases w with
  | w8 => rfl
  | w16 | w32 | w64 | w128 =>
    simp only [Width.half?, Option.bind_eq_bind, Option.bind_some, Nat.add_assoc]
    simp only [Width.bytes] at hx
    rw [hc x _ (by simp only [Width.bytes]; omega), hc _ _ (by simp only [Width.bytes]; omega)]



/-! ## Writes and windows -/

/-- One step of `clear`. -/
def clearStep (a n : Nat) (m : Mem 𝕜) (k : Nat) : Mem 𝕜 :=
  match m.rd (a + k - 7) with
  | some c => if Mem.overlaps (a + k - 7) c.w a n then m.wr (a + k - 7) none else m
  | none => m

theorem clear_eq (m : Mem 𝕜) (a n : Nat) : m.clear a n = (List.range (n + 7)).foldl (clearStep a n) m := rfl

theorem clearStep_rd (a n : Nat) (m : Mem 𝕜) (k y : Nat) :
    (clearStep a n m k).rd y =
      if a + k - 7 = y ∧ (∃ c, m.rd y = some c ∧ Mem.overlaps y c.w a n = true) then none else m.rd y := by
  unfold clearStep
  rcases hr : m.rd (a + k - 7) with _ | c
  · simp only
    by_cases hy : a + k - 7 = y
    · subst hy; simp [hr]
    · simp [hy]
  · simp only
    split_ifs with ho h2 h2
    · obtain ⟨rfl, -⟩ := h2; exact Mem.rd_wr_eq _ _ _
    · exact Mem.rd_wr_ne _ _ (fun he => h2 ⟨he, c, he ▸ hr, he ▸ ho⟩)
    · obtain ⟨rfl, c', hc', ho'⟩ := h2
      rw [hr] at hc'; cases hc'; exact absurd ho' ho
    · rfl

/-- What `clear` leaves: a cell goes when it starts at a visited place and overlaps the range. -/
theorem clear_rd (m : Mem 𝕜) (a n : Nat) : ∀ N (y : Nat),
    ((List.range N).foldl (clearStep a n) m).rd y =
    if (∃ k < N, a + k - 7 = y) ∧ (∃ c, m.rd y = some c ∧ Mem.overlaps y c.w a n = true) then none
    else m.rd y := by
  intro N
  induction N with
  | zero => intro y; simp
  | succ N ih =>
    intro y
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, clearStep_rd]
    simp only [ih]
    have hP : (∃ k < N + 1, a + k - 7 = y) ↔ (∃ k < N, a + k - 7 = y) ∨ a + N - 7 = y := by
      constructor
      · rintro ⟨k, hk, he⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
        · exact .inl ⟨k, h, he⟩
        · subst h; exact .inr he
      · rintro (⟨k, hk, he⟩ | he)
        · exact ⟨k, by omega, he⟩
        · exact ⟨N, by omega, he⟩
    by_cases h1 : (∃ k < N, a + k - 7 = y) ∧ (∃ c, m.rd y = some c ∧ Mem.overlaps y c.w a n = true)
    · simp only [if_pos h1, reduceCtorEq, false_and, exists_false, and_false, ite_self]
      rw [if_pos ⟨hP.mpr (.inl h1.1), h1.2⟩]
    · simp only [if_neg h1]
      by_cases h2 : a + N - 7 = y ∧ (∃ c, m.rd y = some c ∧ Mem.overlaps y c.w a n = true)
      · rw [if_pos h2, if_pos ⟨hP.mpr (.inr h2.1), h2.2⟩]
      · rw [if_neg h2, if_neg (fun h3 => (hP.mp h3.1).elim (fun h => h1 ⟨h, h3.2⟩) (fun h => h2 ⟨h, h3.2⟩))]

theorem clear_rd_none (m : Mem 𝕜) {a n y : Nat} (hv : ∃ k < n + 7, a + k - 7 = y)
    (hc : ∃ c, m.rd y = some c ∧ Mem.overlaps y c.w a n = true) : (m.clear a n).rd y = none := by
  rw [clear_eq, clear_rd, if_pos ⟨hv, hc⟩]

theorem clear_rd_keep (m : Mem 𝕜) (a n y : Nat) :
    (m.clear a n).rd y = m.rd y ∨ ∃ c, m.rd y = some c ∧ Mem.overlaps y c.w a n = true ∧ (m.clear a n).rd y = none := by
  rw [clear_eq, clear_rd]
  split_ifs with h
  · obtain ⟨-, c, h1, h2⟩ := h; exact .inr ⟨c, h1, h2, rfl⟩
  · exact .inl rfl

theorem overlaps_iff (y : Nat) (w : Width) (a n : Nat) :
    Mem.overlaps y w a n = true ↔ y < a + n ∧ a < y + w.bytes := by
  simp [Mem.overlaps]

/-- `clear` away from a window leaves the window's cells. -/
theorem clear_win (m : Mem 𝕜) {a n b : Nat} (hab : b + 16 ≤ a ∨ a + n ≤ b) : WinEq (m.clear a n) b m b := by
  intro k hk
  simp only [fitAt]
  rcases clear_rd_keep m a n (b + k) with h | ⟨c, hrc, ho, h⟩
  · rw [h]
  · rw [h, hrc]
    rw [overlaps_iff] at ho
    simp only
    split_ifs with hf
    · omega
    · rfl

/-- One step of `copy`. -/
def copyStep (src : Mem 𝕜) (s d n : Nat) (m : Mem 𝕜) (k : Nat) : Mem 𝕜 :=
  match src.rd (s + k) with
  | some c => if k + c.w.bytes ≤ n then m.wr (d + k) (some c) else m
  | none => m

theorem copy_eq (dm src : Mem 𝕜) (d s n : Nat) :
    dm.copy d src s n = (List.range n).foldl (copyStep src s d n) (dm.clear d n) := rfl

theorem copyStep_rd (src : Mem 𝕜) (s d n : Nat) (m : Mem 𝕜) (k y : Nat) :
    (copyStep src s d n m k).rd y =
      if d + k = y then (match src.rd (s + k) with
        | some c => if k + c.w.bytes ≤ n then some c else m.rd y
        | none => m.rd y) else m.rd y := by
  unfold copyStep
  by_cases hy : d + k = y
  · subst hy
    simp only [if_true]
    split
    · split_ifs
      · exact Mem.rd_wr_eq _ _ _
      · rfl
    · rfl
  · simp only [hy, if_false]
    split
    · split_ifs
      · exact Mem.rd_wr_ne _ _ hy
      · rfl
    · rfl

/-- What `copy` writes: a source cell that fits, at its place. -/
theorem copy_rd (base src : Mem 𝕜) (d s n : Nat) : ∀ N (y : Nat),
    ((List.range N).foldl (copyStep src s d n) base).rd y =
    if d ≤ y ∧ y < d + N then
      (match src.rd (s + (y - d)) with
        | some c => if (y - d) + c.w.bytes ≤ n then some c else base.rd y
        | none => base.rd y)
    else base.rd y := by
  intro N
  induction N with
  | zero => intro y; simp
  | succ N ih =>
    intro y
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, copyStep_rd]
    by_cases hy : d + N = y
    · subst hy
      have hr : ((List.range N).foldl (copyStep src s d n) base).rd (d + N) = base.rd (d + N) := by
        rw [ih, if_neg (show ¬ (d ≤ d + N ∧ d + N < d + N) by omega)]
      rw [if_pos rfl, hr, if_pos (show d ≤ d + N ∧ d + N < d + (N + 1) by omega), show d + N - d = N by omega]
    · rw [if_neg hy, ih]
      by_cases h1 : d ≤ y ∧ y < d + N
      · rw [if_pos h1, if_pos (show d ≤ y ∧ y < d + (N + 1) by omega)]
      · rw [if_neg h1, if_neg (show ¬ (d ≤ y ∧ y < d + (N + 1)) by omega)]

theorem copy_rd_in (dm src : Mem 𝕜) {d s n y : Nat} (hy : d ≤ y ∧ y < d + n) :
    (dm.copy d src s n).rd y =
      (match src.rd (s + (y - d)) with
        | some c => if (y - d) + c.w.bytes ≤ n then some c else (dm.clear d n).rd y
        | none => (dm.clear d n).rd y) := by
  rw [copy_eq, copy_rd, if_pos hy]

theorem copy_rd_out (dm src : Mem 𝕜) {d s n y : Nat} (hy : ¬ (d ≤ y ∧ y < d + n)) :
    (dm.copy d src s n).rd y = (dm.clear d n).rd y := by
  rw [copy_eq, copy_rd, if_neg hy]

/-- A 16-byte copy gives its destination window the source window's cells. -/
theorem copy_win (dm src : Mem 𝕜) (d s : Nat) : WinEq (dm.copy d src s 16) d src s := by
  intro k hk
  simp only [fitAt]
  rw [copy_rd_in dm src (show d ≤ d + k ∧ d + k < d + 16 by omega), show d + k - d = k by omega]
  have hcl : (dm.clear d 16).rd (d + k) = none := by
    rcases hr : dm.rd (d + k) with _ | c
    · rcases clear_rd_keep dm d 16 (d + k) with h | ⟨c, h1, -, h⟩
      · rw [h, hr]
      · exact h
    · exact clear_rd_none dm ⟨k + 7, by omega, by omega⟩ ⟨c, hr, by rw [overlaps_iff]; have := c.w.bytes_pos; omega⟩
  rcases hr : src.rd (s + k) with _ | c
  · simp only [hcl]
  · simp only
    split_ifs with hf
    · simp [hf]
    · simp [hcl]

/-- A 16-byte copy away from a window leaves the window's cells. -/
theorem copy_win_out (dm src : Mem 𝕜) {d s b : Nat} (hdb : b + 16 ≤ d ∨ d + 16 ≤ b) :
    WinEq (dm.copy d src s 16) b dm b := by
  intro k hk
  have hcw := clear_win dm hdb k hk
  simp only [fitAt] at hcw ⊢
  rw [copy_rd_out dm src (show ¬ (d ≤ b + k ∧ b + k < d + 16) by omega)]
  exact hcw

/-- Zero bytes of zeros only drop the cells straddling the place. -/
theorem zero_nil_win (m : Mem 𝕜) (b : Nat) : WinEq (m.zero (b + 16) 0) b m b := by
  have : m.zero (b + 16) 0 = m.clear (b + 16) 0 := by simp [Mem.zero]
  rw [this]
  exact clear_win m (.inl le_rfl)

/-- Zero bytes of zeros after a 16-byte range leave a window apart from it. -/
theorem zero_nil_win' (m : Mem 𝕜) {a b : Nat} (h : b + 16 ≤ a ∨ a + 16 ≤ b) : WinEq (m.zero (a + 16) 0) b m b := by
  have : m.zero (a + 16) 0 = m.clear (a + 16) 0 := by simp [Mem.zero]
  rw [this]
  exact clear_win m (by omega)

end Sol.Tc.MemWin
