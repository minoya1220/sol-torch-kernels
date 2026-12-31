import Sol.Conc

/-! # Integer polynomials over launch symbols

A polynomial with integer coefficients in symbols `a 0, a 1, …`, each `0 ≤ a i ≤ B i`: a list of
monomials (a sorted list of symbol indices) with their coefficients, kept sorted with no zero
coefficient (`norm`), so two equal-valued polynomials built by `add`, `mul` and `norm` from the same
pieces are the same list. `ival` bounds a polynomial's value from the symbols' bounds. -/

namespace Sol.Tc.Poly

abbrev Mono := List Nat
abbrev Poly := List (Mono × Int)

def monoEval (a : Nat → Int) (m : Mono) : Int := m.foldr (fun i acc => a i * acc) 1
def eval (a : Nat → Int) (p : Poly) : Int := p.foldr (fun mc acc => mc.2 * monoEval a mc.1 + acc) 0

@[simp] theorem monoEval_nil (a : Nat → Int) : monoEval a [] = 1 := rfl
@[simp] theorem monoEval_cons (a : Nat → Int) (i : Nat) (m : Mono) :
    monoEval a (i :: m) = a i * monoEval a m := rfl
@[simp] theorem eval_nil (a : Nat → Int) : eval a [] = 0 := rfl
@[simp] theorem eval_cons (a : Nat → Int) (mc : Mono × Int) (p : Poly) :
    eval a (mc :: p) = mc.2 * monoEval a mc.1 + eval a p := rfl

theorem monoEval_append (a : Nat → Int) (m n : Mono) :
    monoEval a (m ++ n) = monoEval a m * monoEval a n := by
  induction m with
  | nil => simp
  | cons i m ih => simp [ih, mul_assoc]

/-- Insert a symbol index into a sorted monomial. -/
def insIdx (i : Nat) : Mono → Mono
  | [] => [i]
  | j :: m => if i ≤ j then i :: j :: m else j :: insIdx i m

def sortMono : Mono → Mono
  | [] => []
  | i :: m => insIdx i (sortMono m)

theorem monoEval_insIdx (a : Nat → Int) (i : Nat) (m : Mono) :
    monoEval a (insIdx i m) = a i * monoEval a m := by
  induction m with
  | nil => simp [insIdx]
  | cons j m ih =>
    unfold insIdx; split
    · rfl
    · simp only [monoEval_cons, ih]; ring

theorem monoEval_sortMono (a : Nat → Int) (m : Mono) : monoEval a (sortMono m) = monoEval a m := by
  induction m with
  | nil => rfl
  | cons i m ih => simp [sortMono, monoEval_insIdx, ih]

/-- Lexicographic order on monomials. -/
def monoLt : Mono → Mono → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | i :: m, j :: n => i < j || (i == j && monoLt m n)

/-- Add `c` times monomial `m` into a sorted polynomial. -/
def ins (m : Mono) (c : Int) : Poly → Poly
  | [] => if c = 0 then [] else [(m, c)]
  | (m', c') :: p =>
    if m = m' then (if c + c' = 0 then p else (m, c + c') :: p)
    else if monoLt m m' then (if c = 0 then (m', c') :: p else (m, c) :: (m', c') :: p)
    else (m', c') :: ins m c p

theorem eval_ins (a : Nat → Int) (m : Mono) (c : Int) (p : Poly) :
    eval a (ins m c p) = c * monoEval a m + eval a p := by
  induction p with
  | nil => unfold ins; split <;> simp_all
  | cons mc p ih =>
    obtain ⟨m', c'⟩ := mc
    unfold ins
    split
    · rename_i h; subst h
      split
      · rename_i h2
        simp only [eval_cons]
        have : c' = -c := by omega
        subst this; ring
      · simp only [eval_cons]; ring
    · split
      · split
        · rename_i h; subst h; simp
        · simp
      · simp only [eval_cons, ih]; ring

def norm (p : Poly) : Poly := p.foldr (fun mc acc => ins (sortMono mc.1) mc.2 acc) []

theorem eval_norm (a : Nat → Int) (p : Poly) : eval a (norm p) = eval a p := by
  induction p with
  | nil => rfl
  | cons mc p ih =>
    simp only [norm, List.foldr_cons] at ih ⊢
    rw [eval_ins, monoEval_sortMono, ih, eval_cons]

def const (c : Int) : Poly := if c = 0 then [] else [([], c)]
def atom (i : Nat) : Poly := [([i], 1)]
def add (p q : Poly) : Poly := norm (p ++ q)
def neg (p : Poly) : Poly := p.map fun mc => (mc.1, -mc.2)
def sub (p q : Poly) : Poly := add p (neg q)
def scale (k : Int) (p : Poly) : Poly := norm (p.map fun mc => (mc.1, k * mc.2))
def mul (p q : Poly) : Poly := norm (p.flatMap fun x => q.map fun y => (x.1 ++ y.1, x.2 * y.2))

theorem eval_append (a : Nat → Int) (p q : Poly) : eval a (p ++ q) = eval a p + eval a q := by
  induction p with
  | nil => simp
  | cons mc p ih => simp [ih]; ring

@[simp] theorem eval_const (a : Nat → Int) (c : Int) : eval a (const c) = c := by
  unfold const; split <;> simp_all

@[simp] theorem eval_atom (a : Nat → Int) (i : Nat) : eval a (atom i) = a i := by simp [atom]

@[simp] theorem eval_add (a : Nat → Int) (p q : Poly) : eval a (add p q) = eval a p + eval a q := by
  simp [add, eval_norm, eval_append]

@[simp] theorem eval_neg (a : Nat → Int) (p : Poly) : eval a (neg p) = - eval a p := by
  induction p with
  | nil => simp [neg]
  | cons mc p ih => simp only [neg, List.map_cons, eval_cons] at ih ⊢; rw [ih]; ring

@[simp] theorem eval_sub (a : Nat → Int) (p q : Poly) : eval a (sub p q) = eval a p - eval a q := by
  simp [sub]; ring

@[simp] theorem eval_scale (a : Nat → Int) (k : Int) (p : Poly) : eval a (scale k p) = k * eval a p := by
  unfold scale; rw [eval_norm]
  induction p with
  | nil => simp
  | cons mc p ih => simp only [List.map_cons, eval_cons] at ih ⊢; rw [ih]; ring

theorem eval_mapMul (a : Nat → Int) (x : Mono × Int) (q : Poly) :
    eval a (q.map fun y => (x.1 ++ y.1, x.2 * y.2)) = x.2 * monoEval a x.1 * eval a q := by
  induction q with
  | nil => simp
  | cons y q ih => simp only [List.map_cons, eval_cons, ih, monoEval_append]; ring

@[simp] theorem eval_mul (a : Nat → Int) (p q : Poly) : eval a (mul p q) = eval a p * eval a q := by
  unfold mul; rw [eval_norm]
  induction p with
  | nil => simp
  | cons x p ih => simp only [List.flatMap_cons, eval_append, eval_mapMul, ih, eval_cons]; ring

/-! ## Bounds -/

/-- The largest value of a monomial when each symbol `i` is at most `B i`. -/
def monoMax (B : Nat → Nat) (m : Mono) : Int := m.foldr (fun i acc => (B i : Int) * acc) 1

/-- Symbols within their bounds. -/
def InB (B : Nat → Nat) (a : Nat → Int) : Prop := ∀ i, 0 ≤ a i ∧ a i ≤ B i

theorem monoEval_bounds {B : Nat → Nat} {a : Nat → Int} (h : InB B a) (m : Mono) :
    0 ≤ monoEval a m ∧ monoEval a m ≤ monoMax B m := by
  induction m with
  | nil => simp [monoMax]
  | cons i m ih =>
    simp only [monoEval_cons, monoMax, List.foldr_cons] at ih ⊢
    obtain ⟨h0, h1⟩ := h i
    exact ⟨mul_nonneg h0 ih.1, mul_le_mul h1 ih.2 ih.1 (by omega)⟩

/-- The least value of a monomial: `1` for the empty one, else `0`. -/
def monoMin (m : Mono) : Int := if m = [] then 1 else 0

theorem monoMin_le {a : Nat → Int} {B : Nat → Nat} (h : InB B a) (m : Mono) : monoMin m ≤ monoEval a m := by
  unfold monoMin; split
  · subst_vars; simp
  · exact (monoEval_bounds h m).1

/-- Lower and upper bounds of a polynomial's value. -/
def ival (B : Nat → Nat) (p : Poly) : Int × Int :=
  p.foldr (fun mc acc =>
    if 0 ≤ mc.2 then (acc.1 + mc.2 * monoMin mc.1, acc.2 + mc.2 * monoMax B mc.1)
    else (acc.1 + mc.2 * monoMax B mc.1, acc.2 + mc.2 * monoMin mc.1)) (0, 0)

theorem ival_sound {B : Nat → Nat} {a : Nat → Int} (h : InB B a) (p : Poly) :
    (ival B p).1 ≤ eval a p ∧ eval a p ≤ (ival B p).2 := by
  induction p with
  | nil => simp [ival]
  | cons mc p ih =>
    obtain ⟨m, c⟩ := mc
    have hb := monoEval_bounds h m
    have hm := monoMin_le h m
    simp only [ival, List.foldr_cons, eval_cons] at ih ⊢
    split
    · rename_i hc
      refine ⟨?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left hm hc; linarith [ih.1]
      · have := mul_le_mul_of_nonneg_left hb.2 hc; linarith [ih.2]
    · rename_i hc
      have hc' : c ≤ 0 := by omega
      refine ⟨?_, ?_⟩
      · have := mul_le_mul_of_nonpos_left hb.2 hc'; linarith [ih.1]
      · have := mul_le_mul_of_nonpos_left hm hc'; linarith [ih.2]

/-- Every coefficient is a multiple of `k`. -/
def allDvd (k : Int) (p : Poly) : Bool := p.all fun mc => mc.2 % k == 0
def divBy (k : Int) (p : Poly) : Poly := p.map fun mc => (mc.1, mc.2 / k)

theorem eval_divBy (a : Nat → Int) {k : Int} {p : Poly} (h : allDvd k p = true) :
    eval a p = k * eval a (divBy k p) := by
  induction p with
  | nil => simp [divBy]
  | cons mc p ih =>
    simp only [allDvd, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [divBy, List.map_cons, eval_cons] at ih ⊢
    rw [ih h.2]
    have := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h.1)
    rw [mul_add, ← mul_assoc, mul_comm k (mc.2 / k), this]

/-- The constant value of a polynomial with no symbol. -/
def asConst : Poly → Option Int
  | [] => some 0
  | [([], c)] => some c
  | _ => none

theorem eval_of_asConst {a : Nat → Int} {p : Poly} {c : Int} (h : asConst p = some c) : eval a p = c := by
  unfold asConst at h
  split at h <;> simp_all

end Sol.Tc.Poly
