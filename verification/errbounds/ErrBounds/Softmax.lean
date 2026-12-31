import ErrBounds.Sum

/-!
# The online softmax update and merge along a plan

The kernel's state for softmax (and logsumexp) is a running maximum `m` and a running sum `s`
of `exp(x - m)` (`lse_update` and `lse_combine` in `src/sol_kernels/reduction_ops.py`). For
finite inputs its selects reduce to these cases, which `upd` and `comb` write out:

* update with `x`: if `x > m`, the new state is `(x, s * exp(m - x) + 1)`; otherwise
  `(m, s + e)` with `e = 1` when `x = m` and `exp(x - m)` otherwise. The empty state
  `(-inf, 0)` becomes `(x, 1)` exactly.
* merge of `(ma, sa)` and `(mb, sb)`: equal maxima give `sa + sb`; otherwise the side with the
  smaller maximum is rescaled, `sa + sb * exp(mb - ma)` when `mb < ma`. An empty side leaves the
  other state unchanged (its sum is `0 * exp(-inf) = 0`).

The model of each float operation, all hypotheses of the theorems below:

* `add`: relative error `u` (`RelAdd`).
* `ma a b c`, the computed `a * b + c`: within `u |ab + c| + u (1 + u) |ab| + ηm` of the exact
  value. This holds for a fused multiply-add and for a rounded multiply followed by a rounded
  add in either order (`ma_of_mul_add`), so the theorems do not depend on whether the compiler
  fuses `s * e + 1`.
* `E a b`, the computed `exp(a - b)` (a rounded subtraction, then the GPU's exp), for row
  elements `a ≤ b`: within `εE exp(a - b) + ηE` of the exact value. This is the assumed per-call
  bound on exp; `εE` has to cover the subtraction's rounding, whose effect grows with `b - a`, so
  it depends on the row's range. `ηE` covers results flushed to zero.
* `ex` is the real exponential, given by the properties the proofs use (`ExpLike`).

`plan_good`: for every plan whose elements number at most `N`, the computed state is
`(max, ŝ)` with `|ŝ - ∑ exp(xᵢ - max)| ≤ (ρ ^ height - 1) ∑ exp(xᵢ - max)`, where
`ρ = (1 + u)² (1 + εE + N ηE + ηm)`. `out_err` then bounds each output `exp(x - m) * (1 / ŝ)`.
-/

noncomputable section

namespace ErrBounds

/-- The properties of `exp` the proofs use. `Real.exp` has them (`ErrBounds.RealExp`). -/
structure ExpLike (ex : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < ex x
  zero : ex 0 = 1
  add : ∀ a b, ex (a + b) = ex a * ex b
  mono : ∀ a b, a ≤ b → ex a ≤ ex b

/-- The float operations of the online softmax. -/
structure SMOps where
  add : ℝ → ℝ → ℝ
  ma : ℝ → ℝ → ℝ → ℝ   -- the computed a * b + c
  E : ℝ → ℝ → ℝ        -- the computed exp(a - b)

/-- `lse_update` for finite values. `none` is the empty state `(-inf, 0)`. -/
def upd (o : SMOps) : Option (ℝ × ℝ) → ℝ → Option (ℝ × ℝ)
  | none, x => some (x, 1)
  | some (m, s), x =>
    if m < x then some (x, o.ma s (o.E m x) 1)
    else some (m, o.add s (if x = m then 1 else o.E x m))

/-- `lse_combine` for finite values. -/
def comb (o : SMOps) : Option (ℝ × ℝ) → Option (ℝ × ℝ) → Option (ℝ × ℝ)
  | none, b => b
  | some a, none => some a
  | some (ma, sa), some (mb, sb) =>
    if ma = mb then some (ma, o.add sa sb)
    else if mb < ma then some (ma, o.ma sb (o.E mb ma) sa)
    else some (mb, o.ma sa (o.E ma mb) sb)

/-- The state a plan computes. -/
def fstate (o : SMOps) : Plan → Option (ℝ × ℝ)
  | .chain xs => xs.foldl (upd o) none
  | .node l r => comb o (fstate o l) (fstate o r)

/-- The exact sum `∑ exp(y - m)` over a list. -/
def esum (ex : ℝ → ℝ) (m : ℝ) (S : List ℝ) : ℝ := lsum (fun y => ex (y - m)) S

/-- A state is good for the list of elements it has folded: empty for no elements, else the
exact maximum and a sum within relative error `θ` of the exact one. -/
def Good (ex : ℝ → ℝ) (θ : ℝ) (S : List ℝ) : Option (ℝ × ℝ) → Prop
  | none => S = []
  | some (m, s) => m ∈ S ∧ (∀ y ∈ S, y ≤ m) ∧ |s - esum ex m S| ≤ θ * esum ex m S

section lemmas

variable {ex : ℝ → ℝ} (hx : ExpLike ex)
include hx

theorem esum_nonneg (m : ℝ) (S : List ℝ) : 0 ≤ esum ex m S :=
  lsum_nonneg (fun y => (hx.pos _).le) S

omit hx in
theorem esum_append (m : ℝ) (S T : List ℝ) : esum ex m (S ++ T) = esum ex m S + esum ex m T := lsum_append _ _ _

theorem esum_ge_one {m : ℝ} {S : List ℝ} (hm : m ∈ S) : 1 ≤ esum ex m S := by
  induction S with
  | nil => simp at hm
  | cons y S ih =>
    simp only [esum, lsum_cons] at *
    rcases List.mem_cons.1 hm with h | h
    · subst h; simp only [sub_self, hx.zero]; linarith [lsum_nonneg (fun y => (hx.pos (y - m)).le) S]
    · linarith [ih h, hx.pos (y - m)]

theorem esum_le_length {m : ℝ} {S : List ℝ} (hS : ∀ y ∈ S, y ≤ m) : esum ex m S ≤ S.length := by
  induction S with
  | nil => simp [esum]
  | cons y S ih =>
    simp only [esum, lsum_cons, List.length_cons, Nat.cast_succ] at *
    have h1 : ex (y - m) ≤ 1 := by
      rw [← hx.zero]; exact hx.mono _ _ (by linarith [hS y (by simp)])
    linarith [ih (fun z hz => hS z (by simp [hz]))]

/-- Moving the reference from `m` to `m'` scales every term by `exp(m - m')`. -/
theorem esum_shift (m m' : ℝ) (S : List ℝ) : esum ex m' S = esum ex m S * ex (m - m') := by
  induction S with
  | nil => simp [esum]
  | cons y S ih =>
    have e : ex (y - m') = ex (y - m) * ex (m - m') := by rw [← hx.add]; ring_nf
    simp only [esum, lsum_cons] at *
    rw [e, ih]; ring

theorem ex_le_one {a b : ℝ} (h : a ≤ b) : ex (a - b) ≤ 1 := by
  rw [← hx.zero]; exact hx.mono _ _ (by linarith)

end lemmas

variable {u εE ηE ηm : ℝ}

/-- The growth factor of one update or merge. -/
def rho (u εE ηE ηm N : ℝ) : ℝ := (1 + u) ^ 2 * (1 + εE + N * ηE + ηm)

/-- The model of `ma`. -/
def MaModel (u ηm : ℝ) (ma : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ a b c, |ma a b c - (a * b + c)| ≤ u * |a * b + c| + u * (1 + u) * |a * b| + ηm

/-- A rounded multiply then a rounded add, in either order, satisfies the model of `ma`. -/
theorem ma_of_mul_add {add mul : ℝ → ℝ → ℝ} (hu : 0 ≤ u) (ha : RelAdd u add) (hm : RelMul u ηm mul) :
    MaModel u ((1 + u) * ηm) (fun a b c => add (mul a b) c) ∧
    MaModel u ((1 + u) * ηm) (fun a b c => add c (mul a b)) := by
  have key : ∀ f a b c, |f - (mul a b + c)| ≤ u * |mul a b + c| →
      |f - (a * b + c)| ≤ u * |a * b + c| + u * (1 + u) * |a * b| + (1 + u) * ηm := fun f a b c h => by
    linarith [round_step (η := 0) (B := |a * b + c|) hu (by simpa using h)
      (show |mul a b + c - (a * b + c)| ≤ u * |a * b| + ηm by simpa using hm a b) le_rfl]
  exact ⟨fun a b c => key _ a b c (ha _ _), fun a b c => key _ a b c (by simpa [add_comm] using ha c (mul a b))⟩

/-- A plain rounded add of two approximations, the first with relative error `α` plus an
absolute `β₁`, the second with `α` plus `β₂`, when the exact total is at least 1. -/
theorem plain_add {add : ℝ → ℝ → ℝ} (hu : 0 ≤ u) (ha : RelAdd u add) {X Y X' Y' α β₁ β₂ : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (h1 : 1 ≤ X + Y) (hα : 0 ≤ α) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (eX : |X' - X| ≤ α * X + β₁) (eY : |Y' - Y| ≤ α * Y + β₂) :
    |add X' Y' - (X + Y)| ≤ ((1 + u) * (1 + α + β₁ + β₂) - 1) * (X + Y) := by
  have hb : β₁ + β₂ ≤ (β₁ + β₂) * (X + Y) := le_mul_of_one_le_right (by linarith) h1
  have e1 : |X' + Y' - (X + Y)| ≤ (α + β₁ + β₂) * (X + Y) := by tri [eX, eY]
  linarith [round_step hu (ha.zero X' Y') e1 (abs_of_nonneg (by linarith)).le]

/-- A rescale and add: `ma ŝ ê ĉ` against `s g + c`, where `ŝ` and `ĉ` carry relative error `θ`,
`ê` approximates `g = exp(·) ≤ 1` as `E` does, `s ≤ N` and `c ≥ 1`. -/
theorem rescale_add {ma : ℝ → ℝ → ℝ → ℝ} (hu : 0 ≤ u) (hεE : 0 ≤ εE) (hηE : 0 ≤ ηE) (hηm : 0 ≤ ηm)
    (hma : MaModel u ηm ma) {N θ s g c s' e' c' : ℝ} (hθ : 0 ≤ θ) (hs : 0 ≤ s) (hsN : s ≤ N)
    (hg : 0 < g) (hg1 : g ≤ 1) (hc : 1 ≤ c)
    (es : |s' - s| ≤ θ * s) (ec : |c' - c| ≤ θ * c) (ee : |e' - g| ≤ εE * g + ηE) :
    |ma s' e' c' - (s * g + c)| ≤ (rho u εE ηE ηm N * (1 + θ) - 1) * (s * g + c) := by
  set T := s * g + c with hT
  have hsg : 0 ≤ s * g := mul_nonneg hs hg.le
  have hT1 : 1 ≤ T := by linarith
  have hN : 0 ≤ N := hs.trans hsN
  -- the product's error
  have he1 : |e'| ≤ g + (εE * g + ηE) := by simpa [abs_of_pos hg] using abs_le_of_sub ee
  have hP : |s' * e' - s * g| ≤ s * g * (θ * (1 + εE) + εE) + N * ηE * (1 + θ) * T := by
    have b3 : s * (ηE * (1 + θ)) ≤ N * T * (ηE * (1 + θ)) :=
      mul_le_mul_of_nonneg_right (hsN.trans (le_mul_of_one_le_right hN hT1)) (by positivity)
    tri [abs_mul_le es he1, abs_mul_le (abs_of_nonneg hs).le ee]
  set a := (1 + θ) * (1 + εE + N * ηE) - 1 with ha
  have k : 0 ≤ θ * εE + εE := by positivity
  have k1 : s * g * (θ * εE + εE) ≤ T * (θ * εE + εE) := mul_le_mul_of_nonneg_right (by linarith) k
  have hsum : |s' * e' + c' - T| ≤ a * T := by rw [ha]; tri [hP, ec]
  have hPabs : |s' * e'| ≤ (1 + a) * T := by
    have := abs_le_of_sub hP
    rw [abs_of_nonneg hsg] at this
    rw [ha]; nlinarith
  have hm := round_step (η := u * (1 + u) * |s' * e'| + ηm) hu (by linarith [hma s' e' c']) hsum
    (abs_of_nonneg (by linarith : 0 ≤ T)).le
  have t2 : u * (1 + u) * |s' * e'| ≤ u * (1 + u) * ((1 + a) * T) :=
    mul_le_mul_of_nonneg_left hPabs (by positivity)
  have t3 : ηm * 1 ≤ ηm * ((1 + u) ^ 2 * (1 + θ) * T) :=
    mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow_of_nonneg hu 2) (by linarith)) hT1) hηm
  have e : (rho u εE ηE ηm N * (1 + θ) - 1) * T =
      a * T + u * (T + a * T) + u * (1 + u) * ((1 + a) * T) + ηm * ((1 + u) ^ 2 * (1 + θ) * T) := by
    unfold rho; rw [ha]; ring
  rw [e]; linarith

end ErrBounds

end
