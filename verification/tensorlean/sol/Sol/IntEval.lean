import Sol.NzDiv
open PtxSem.Semantics PtxSem.Symbolic

/-! Values of PTX integer operations on operands that are nonnegative and below half the
width's range: no wrap-around, no sign trouble. -/

namespace Sol.IntEval

theorem eval_app2 {env : Var → Option ℤ} {f : Fn2} {a b : SymTerm} {x y : ℤ}
    (ha : a.eval env = some x) (hb : b.eval env = some y) :
    (SymTerm.app2 f a b).eval env = f.eval x y := by
  simp [SymTerm.eval, ha, hb]

theorem eval_app1 {env : Var → Option ℤ} {f : Fn1} {a : SymTerm} {x : ℤ}
    (ha : a.eval env = some x) (hf : f ≠ .initCell .w8 ∧ f ≠ .initCell .w16 ∧ f ≠ .initCell .w32 ∧
      f ≠ .initCell .w64 ∧ f ≠ .initCell .w128) :
    (SymTerm.app1 f a).eval env = f.eval x := by
  simp only [SymTerm.eval, ha, Option.bind_eq_bind, Option.bind_some]
  cases f <;> simp_all [Fn1.evalIn]
  rename_i w; cases w <;> simp_all

theorem eval_const {env : Var → Option ℤ} (z : ℤ) : (SymTerm.const z).eval env = some z := rfl

theorem eval_var {env : Var → Option ℤ} (v : Var) : (SymTerm.var v).eval env = env v := rfl

def Half (w : Width) (x : ℤ) : Prop := 0 ≤ x ∧ x < 2 ^ (w.bits - 1)

theorem half_lt_full (w : Width) : (2 : ℤ) ^ (w.bits - 1) < 2 ^ w.bits := by
  cases w <;> norm_num [Width.bits]

theorem read_half {t : ITy} {x : ℤ} (h : Half t.width x) : t.read x = x := by
  obtain ⟨_, h1⟩ := h
  unfold ITy.read toSigned; split_ifs with h2 h3 <;> first | rfl | exact absurd h3 (not_le.mpr h1)

theorem toSigned_half {w : Width} {x : ℤ} (h : Half w x) : toSigned w x = x := by
  obtain ⟨_, h1⟩ := h
  unfold toSigned; split_ifs with h2 <;> first | rfl | exact absurd h2 (not_le.mpr h1)

theorem emod_full {w : Width} {x : ℤ} (h : Half w x) : x % 2 ^ w.bits = x :=
  Int.emod_eq_of_lt h.1 (lt_trans h.2 (half_lt_full w))

theorem ev_add {t : ITy} {x y : ℤ} (hx : Half t.width x) (hy : Half t.width y) (h : Half t.width (x + y)) :
    Fn2.eval (.ibin .add t) x y = some (x + y) := by
  simp [Fn2.eval, IBin.eval, read_half hx, read_half hy, emod_full h]

theorem ev_sub {t : ITy} {x y : ℤ} (hx : Half t.width x) (hy : Half t.width y) (h : Half t.width (x - y)) :
    Fn2.eval (.ibin .sub t) x y = some (x - y) := by
  simp [Fn2.eval, IBin.eval, read_half hx, read_half hy, emod_full h]

theorem ev_mulLo {t : ITy} {x y : ℤ} (hx : Half t.width x) (hy : Half t.width y) (h : Half t.width (x * y)) :
    Fn2.eval (.ibin .mulLo t) x y = some (x * y) := by
  simp [Fn2.eval, IBin.eval, read_half hx, read_half hy, emod_full h]

theorem ev_div {t : ITy} {x y : ℤ} (hx : Half t.width x) (hy : Half t.width y) (hy1 : 1 ≤ y) :
    Fn2.eval (.ibin .div t) x y = some (x / y) := by
  have hq : Half t.width (x / y) := ⟨Int.ediv_nonneg hx.1 (by omega),
    lt_of_le_of_lt (Int.ediv_le_self y hx.1) hx.2⟩
  simp only [Fn2.eval, IBin.eval, read_half hx, read_half hy, Option.map_some]
  rw [if_neg (by omega)]
  simp only [↓reduceIte, Option.map_some, Int.tdiv_eq_ediv_of_nonneg hx.1, emod_full hq]

theorem ev_shl {t : ITy} {x : ℤ} (k : ℕ) (hk : k ≤ t.width.bits) (h : Half t.width (x * 2 ^ k)) :
    Fn2.eval (.shl t) x k = some (x * 2 ^ k) := by
  simp only [Fn2.eval, Int.toNat_natCast, Nat.min_eq_left hk, emod_full h]

theorem ev_shr {t : ITy} {x : ℤ} (k : ℕ) (hk : k ≤ t.width.bits) (hx : Half t.width x) :
    Fn2.eval (.shr t) x k = some (x / 2 ^ k) := by
  have hq : Half t.width (x / 2 ^ k) := ⟨Int.ediv_nonneg hx.1 (by positivity),
    lt_of_le_of_lt (Int.ediv_le_self _ hx.1) hx.2⟩
  simp only [Fn2.eval, Int.toNat_natCast, Nat.min_eq_left hk, read_half hx, emod_full hq]

theorem ev_setp {c : Cmp} {t : ITy} {x y : ℤ} (hx : Half t.width x) (hy : Half t.width y) :
    Fn2.eval (.setp c t) x y = some (if c.eval x y then 1 else 0) := by
  simp only [Fn2.eval]
  split_ifs <;> simp_all [toSigned_half hx, toSigned_half hy]

theorem ev_selp (c a b : ℤ) : Fn3.eval .selp c a b = some (if c = 1 then a else b) := rfl

/-- `cvt.s64.s32` of a nonnegative 32-bit value. -/
theorem ev_cvt_s32_s64 {x : ℤ} (hx : Half .w32 x) :
    Fn1.eval (.cvt true .w32 true .w64 .w64) x = some x := by
  have : Half .w64 x := ⟨hx.1, by have := hx.2; simp only [Width.bits] at *; omega⟩
  simp [Fn1.eval, emod_full hx, toSigned_half hx, emod_full this]

theorem ev_mulWide32 {t : ITy} (ht : t.width = .w32) {x y : ℤ} (hx : Half t.width x) (hy : Half t.width y)
    (h : Half .w64 (x * y)) :
    Fn2.eval (.mulWide t) x y = some (x * y) := by
  simp only [Fn2.eval, ht, reduceCtorEq, ↓reduceIte, read_half hx, read_half hy]
  rw [ht] at hx; congr 1
  have := emod_full h
  simpa [Width.dbl, Width.bits] using this

def Full (w : Width) (x : ℤ) : Prop := 0 ≤ x ∧ x < 2 ^ w.bits

theorem bitsOf_full {w : Width} {x : ℤ} (h : Full w x) : bitsOf w x = x.toNat := by
  simp only [bitsOf]; rw [Int.emod_eq_of_lt h.1 h.2]

theorem ev_and_b {w : Width} {x y : ℤ} (hx : Full w x) (hy : Full w y) :
    Fn2.eval (.ibin .and ⟨.b, w⟩) x y = some ((x.toNat &&& y.toNat : ℕ) : ℤ) := by
  have hlt : ((x.toNat &&& y.toNat : ℕ) : ℤ) < 2 ^ w.bits := by
    have := Nat.and_le_left (n := x.toNat) (m := y.toNat)
    have h2 : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx.1
    have : ((x.toNat &&& y.toNat : ℕ) : ℤ) ≤ x := by rw [← h2]; exact_mod_cast this
    exact lt_of_le_of_lt this hx.2
  simp only [Fn2.eval, IBin.eval, ITy.read, show ¬ (Basic.b = Basic.s) by decide, ↓reduceIte,
    Option.map_some, bitsOf_full hx, bitsOf_full hy]
  rw [Int.emod_eq_of_lt (by positivity) hlt]

theorem ev_xor_b {w : Width} {x y : ℤ} (hx : Full w x) (hy : Full w y) :
    Fn2.eval (.ibin .xor ⟨.b, w⟩) x y = some (((x.toNat ^^^ y.toNat : ℕ) : ℤ) % 2 ^ w.bits) := by
  simp only [Fn2.eval, IBin.eval, ITy.read, show ¬ (Basic.b = Basic.s) by decide, ↓reduceIte,
    Option.map_some, bitsOf_full hx, bitsOf_full hy]

theorem nat_and_mask_low {x k : ℕ} (h : x < 2 ^ k) : x &&& (2 ^ k - 1) = x := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

/-- Clearing the low `k` bits of a multiple of `2^k` changes nothing. -/
theorem nat_and_clear_low {y k m : ℕ} (hy : y < 2 ^ m) :
    (2 ^ k * y) &&& (2 ^ k * (2 ^ m - 1)) = 2 ^ k * y := by
  have := Nat.shiftLeft_and_distrib (a := y) (b := 2 ^ m - 1) (i := k)
  simp only [Nat.shiftLeft_eq] at this
  rw [Nat.mul_comm (2 ^ k) y, Nat.mul_comm (2 ^ k) (2 ^ m - 1), ← this, nat_and_mask_low hy]

theorem nat_and_14 {x : ℕ} (h : x % 16 = 0) : x &&& 14 = 0 := by
  have h1 : (x &&& 14) % 2 ^ 4 = 0 := by
    rw [Nat.and_mod_two_pow]; norm_num [h]
  have h2 : x &&& 14 ≤ 14 := Nat.and_le_right
  omega

theorem nat_and_14_left {y : ℕ} : 14 &&& (16 * y) = 0 := by
  rw [Nat.and_comm]; apply nat_and_14; omega

/-- `(x + 14) & -16 = x` for `x` a multiple of 16 (64-bit). -/
theorem nat_round16 {y : ℕ} (hy : y < 2 ^ 60) :
    (16 * y + 14) &&& (16 * (2 ^ 60 - 1)) = 16 * y := by
  rw [show (16 : ℕ) * y + 14 = 16 * y ||| 14 from Nat.two_pow_add_eq_or_of_lt (i := 4) (by norm_num) y,
    Nat.and_or_distrib_right, show (16 : ℕ) = 2 ^ 4 by norm_num, nat_and_clear_low (k := 4) hy]
  norm_num

end Sol.IntEval
