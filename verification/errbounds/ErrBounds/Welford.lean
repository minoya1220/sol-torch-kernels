import ErrBounds.Kernel

/-!
# Welford's update and Chan's merge along a plan (var, std, var_mean, std_mean, layer_norm)

The kernel's state is a count, a running mean and a sum of squared deviations `M`
(`welford_update` and `welford_combine` in `src/sol_kernels/reduction_ops.py`):

* update with `x`: `n' = n + 1`, `d = x - μ`, `μ' = μ + d / n'`, `M' = M + d (x - μ')`.
* merge: `n = na + nb`, `δ = μb - μa`, `w = nb / n`, `μ = μa + δ w`,
  `M = Ma + Mb + δ δ na w`.

Counts below 2²⁴ are exact in float32, so the model keeps them as naturals. An empty side of a
merge leaves the other state unchanged (its weight is 0 or 1, exactly), and the first update
gives `(1, x, 0)` exactly.

The model of each float operation: `add` and `sub` relative error `u`; `mul` and `div`
relative error `u` (`ud` for `div`) plus an absolute `η` for underflow; `ma a b c` (the
computed `a b + c`, fused or not) as in `MaModel`.

The bound. With every element in `[lo, hi]`, `D = hi - lo` and `|lo|, |hi| ≤ X`, `wbnd P` is an
explicit recursion over the plan that returns, with the count, bounds `α` on the mean's error
and `β` on `M`'s. Its update and merge steps (`αU`, `βU`, `αC`, `βC`) depend on the counts only,
so `gpu/measure.py` evaluates it for each launch. `plan_welford` proves the computed state is
within those bounds of the exact mean and `M = ∑ (x - mean)²`.
-/

noncomputable section

namespace ErrBounds

/-! ## Exact moments of a list -/

def mom1 (S : List ℝ) : ℝ := S.sum
def mom2 (S : List ℝ) : ℝ := lsum (fun y => y ^ 2) S
def wmean (S : List ℝ) : ℝ := mom1 S / S.length
def wm2 (S : List ℝ) : ℝ := mom2 S - mom1 S ^ 2 / S.length

theorem lsum_sq_shift (c : ℝ) (S : List ℝ) :
    lsum (fun y => (y - c) ^ 2) S = mom2 S - 2 * c * mom1 S + S.length * c ^ 2 := by
  induction S with
  | nil => simp [mom1, mom2]
  | cons y S ih => simp only [lsum_cons, ih, mom1, mom2, List.sum_cons, List.length_cons, Nat.cast_succ]; ring

theorem wm2_eq {S : List ℝ} (h : S ≠ []) : wm2 S = lsum (fun y => (y - wmean S) ^ 2) S := by
  have hk : (0 : ℝ) < S.length := by exact_mod_cast List.length_pos_of_ne_nil h
  rw [lsum_sq_shift]; unfold wm2 wmean; field_simp; ring

theorem mom1_bounds {lo hi : ℝ} : ∀ {S : List ℝ}, (∀ y ∈ S, lo ≤ y ∧ y ≤ hi) →
    S.length * lo ≤ mom1 S ∧ mom1 S ≤ S.length * hi
  | [], _ => by simp [mom1]
  | y :: S, h => by
    have := @mom1_bounds lo hi S (fun z hz => h z (by simp [hz]))
    have hy := h y (by simp)
    simp only [mom1, List.sum_cons, List.length_cons, Nat.cast_succ] at *
    constructor <;> nlinarith

theorem wmean_bounds {lo hi : ℝ} {S : List ℝ} (h : ∀ y ∈ S, lo ≤ y ∧ y ≤ hi) (hS : S ≠ []) :
    lo ≤ wmean S ∧ wmean S ≤ hi := by
  have hk : (0 : ℝ) < S.length := by exact_mod_cast List.length_pos_of_ne_nil hS
  obtain ⟨h1, h2⟩ := mom1_bounds h
  unfold wmean
  constructor
  · rw [le_div_iff₀ hk]; linarith
  · rw [div_le_iff₀ hk]; linarith

theorem wm2_bounds {lo hi : ℝ} {S : List ℝ} (h : ∀ y ∈ S, lo ≤ y ∧ y ≤ hi) (hS : S ≠ []) :
    0 ≤ wm2 S ∧ wm2 S ≤ S.length * (hi - lo) ^ 2 := by
  rw [wm2_eq hS]
  obtain ⟨m1, m2⟩ := wmean_bounds h hS
  have key : ∀ T : List ℝ, (∀ y ∈ T, lo ≤ y ∧ y ≤ hi) →
      0 ≤ lsum (fun y => (y - wmean S) ^ 2) T ∧ lsum (fun y => (y - wmean S) ^ 2) T ≤ T.length * (hi - lo) ^ 2 := by
    intro T
    induction T with
    | nil => simp
    | cons y T ih =>
      intro hT
      have := ih (fun z hz => hT z (by simp [hz]))
      have hy := hT y (by simp)
      simp only [lsum_cons, List.length_cons, Nat.cast_succ]
      have : (y - wmean S) ^ 2 ≤ (hi - lo) ^ 2 := by
        apply sq_le_sq' <;> nlinarith
      constructor <;> nlinarith [sq_nonneg (y - wmean S)]
  exact key S h

theorem wmean_snoc {S : List ℝ} (hS : S ≠ []) (x : ℝ) :
    wmean (S ++ [x]) = wmean S + (x - wmean S) / (S.length + 1) := by
  have hk : (0 : ℝ) < S.length := by exact_mod_cast List.length_pos_of_ne_nil hS
  unfold wmean mom1
  simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, List.length_append, List.length_cons,
    List.length_nil, Nat.cast_add, Nat.cast_one, zero_add]
  field_simp; ring

theorem wm2_snoc {S : List ℝ} (hS : S ≠ []) (x : ℝ) :
    wm2 (S ++ [x]) = wm2 S + (x - wmean S) * (x - wmean (S ++ [x])) := by
  have hk : (0 : ℝ) < S.length := by exact_mod_cast List.length_pos_of_ne_nil hS
  rw [wmean_snoc hS]
  unfold wm2 wmean mom1 mom2
  simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, List.length_append, List.length_cons,
    List.length_nil, Nat.cast_add, Nat.cast_one, zero_add, lsum_append, lsum_cons, lsum_nil]
  field_simp; ring

theorem wmean_append {Sa Sb : List ℝ} (ha : Sa ≠ []) (hb : Sb ≠ []) :
    wmean (Sa ++ Sb) = wmean Sa + (wmean Sb - wmean Sa) * (Sb.length / (Sa.length + Sb.length)) := by
  have hka : (0 : ℝ) < Sa.length := by exact_mod_cast List.length_pos_of_ne_nil ha
  have hkb : (0 : ℝ) < Sb.length := by exact_mod_cast List.length_pos_of_ne_nil hb
  unfold wmean mom1
  simp only [List.sum_append, List.length_append, Nat.cast_add]
  field_simp; ring

theorem wm2_append {Sa Sb : List ℝ} (ha : Sa ≠ []) (hb : Sb ≠ []) :
    wm2 (Sa ++ Sb) = wm2 Sa + wm2 Sb +
      (wmean Sb - wmean Sa) * (wmean Sb - wmean Sa) * Sa.length * (Sb.length / (Sa.length + Sb.length)) := by
  have hka : (0 : ℝ) < Sa.length := by exact_mod_cast List.length_pos_of_ne_nil ha
  have hkb : (0 : ℝ) < Sb.length := by exact_mod_cast List.length_pos_of_ne_nil hb
  unfold wm2 wmean mom1 mom2
  simp only [List.sum_append, List.length_append, Nat.cast_add, lsum_append]
  field_simp; ring

/-! ## The computed state -/

structure WOps where
  add : ℝ → ℝ → ℝ
  sub : ℝ → ℝ → ℝ
  mul : ℝ → ℝ → ℝ
  div : ℝ → ℝ → ℝ
  ma : ℝ → ℝ → ℝ → ℝ

def wupd (o : WOps) : Option (ℕ × ℝ × ℝ) → ℝ → Option (ℕ × ℝ × ℝ)
  | none, x => some (1, x, 0)
  | some (k, μ, M), x =>
    let d := o.sub x μ
    let μ' := o.add μ (o.div d ((k : ℝ) + 1))
    some (k + 1, μ', o.ma d (o.sub x μ') M)

def wcomb (o : WOps) : Option (ℕ × ℝ × ℝ) → Option (ℕ × ℝ × ℝ) → Option (ℕ × ℝ × ℝ)
  | none, b => b
  | some a, none => some a
  | some (ka, μa, Ma), some (kb, μb, Mb) =>
    let δ := o.sub μb μa
    let w := o.div (kb : ℝ) ((ka : ℝ) + kb)
    some (ka + kb, o.ma δ w μa, o.ma (o.mul (o.mul δ δ) ka) w (o.add Ma Mb))

def wstate (o : WOps) : Plan → Option (ℕ × ℝ × ℝ)
  | .chain xs => xs.foldl (wupd o) none
  | .node l r => wcomb o (wstate o l) (wstate o r)

/-! ## The bound recursion -/

structure WPar where
  u : ℝ
  ud : ℝ
  η : ℝ
  D : ℝ
  X : ℝ

/-- The mean's bound after an update of a state of `k` elements whose mean is within `α`. -/
def αU (p : WPar) (k α : ℝ) : ℝ :=
  (1 + p.u) * (α * (k / (k + 1)) + (p.u * (p.D + α) + p.ud * (1 + p.u) * (p.D + α)) / (k + 1) + p.η) + p.u * p.X

/-- `M`'s bound after the same update. -/
def βU (p : WPar) (k α β : ℝ) : ℝ :=
  let α' := αU p k α
  let et := α' + p.u * (p.D + α')
  let ed := α + p.u * (p.D + α)
  let ep := ed * (p.D + et) + p.D * et
  ep + β + p.u * ((k + 1) * p.D ^ 2 + ep + β) + p.u * (1 + p.u) * (p.D ^ 2 + ep) + p.η

/-- The weight's error, `|ŵ - w| ≤ ud + η`. -/
def wgt (p : WPar) : ℝ := p.ud + p.η

/-- The mean's bound after a merge of two states whose means are within `α`. -/
def αC (p : WPar) (α : ℝ) : ℝ :=
  let eδ := 2 * α + p.u * (p.D + 2 * α)
  let z := α * (1 + 2 * wgt p) + p.u * (p.D + 2 * α) * (1 + wgt p) + p.D * wgt p
  z + p.u * (p.X + z) + p.u * (1 + p.u) * (p.D + eδ) * (1 + wgt p) + p.η

/-- `M`'s bound after the same merge of `ka` and `kb` elements. -/
def βC (p : WPar) (ka kb α βa βb : ℝ) : ℝ :=
  let k := ka + kb
  let eδ := 2 * α + p.u * (p.D + 2 * α)
  let e1 := eδ * (2 * p.D + eδ) + p.u * (p.D + eδ) ^ 2 + p.η
  let e2 := ka * e1 + p.u * ka * (p.D ^ 2 + e1) + p.η
  let e3 := e2 * (1 + wgt p) + p.D ^ 2 * ka * wgt p
  let e4 := βa + βb + p.u * (k * p.D ^ 2 + βa + βb)
  e3 + e4 + p.u * (k * p.D ^ 2 + e3 + e4) + p.u * (1 + p.u) * (k * p.D ^ 2 + e3) + p.η

def bupd (p : WPar) : Option (ℕ × ℝ × ℝ) → ℝ → Option (ℕ × ℝ × ℝ)
  | none, _ => some (1, 0, 0)
  | some (k, α, β), _ => some (k + 1, αU p k α, βU p k α β)

def bcomb (p : WPar) : Option (ℕ × ℝ × ℝ) → Option (ℕ × ℝ × ℝ) → Option (ℕ × ℝ × ℝ)
  | none, b => b
  | some a, none => some a
  | some (ka, αa, βa), some (kb, αb, βb) => some (ka + kb, αC p (max αa αb), βC p ka kb (max αa αb) βa βb)

def wbnd (p : WPar) : Plan → Option (ℕ × ℝ × ℝ)
  | .chain xs => xs.foldl (bupd p) none
  | .node l r => bcomb p (wbnd p l) (wbnd p r)

/-! ## The hypotheses -/

structure WHyp (o : WOps) (p : WPar) : Prop where
  hu : 0 ≤ p.u
  hud : 0 ≤ p.ud
  hη : 0 ≤ p.η
  hD : 0 ≤ p.D
  hX : 0 ≤ p.X
  add : ∀ a b, |o.add a b - (a + b)| ≤ p.u * |a + b|
  sub : ∀ a b, |o.sub a b - (a - b)| ≤ p.u * |a - b|
  mul : ∀ a b, |o.mul a b - a * b| ≤ p.u * |a * b| + p.η
  div : ∀ a b, |o.div a b - a / b| ≤ p.ud * |a / b| + p.η
  ma : MaModel p.u p.η o.ma

/-- A state is good for its elements: empty for none, else the count and bounds on the mean's
and `M`'s errors. -/
def WGood (S : List ℝ) : Option (ℕ × ℝ × ℝ) → Option (ℕ × ℝ × ℝ) → Prop
  | none, none => S = []
  | some (k, μh, Mh), some (k', α, β) =>
    k = k' ∧ k = S.length ∧ S ≠ [] ∧ 0 ≤ α ∧ 0 ≤ β ∧ |μh - wmean S| ≤ α ∧ |Mh - wm2 S| ≤ β
  | _, _ => False

end ErrBounds

end
