import ErrBounds.Kernel

/-!
# Per-kernel bounds

The row of `n` elements is `x 0, …, x (n-1)`; the launch is described by `shift`, `kv`, `ktx`,
`S` and `T` as in `ErrBounds.Kernel`. `H = T + kv + ktx`, plus `S` when the row is split.

* `rowsum_err`: the float32 sum, `|ŝ - ∑ x| ≤ ((1 + u)^(H) - 1) ∑ |x|`.
* `rowmean_err`: the mean, `|m̂ - ∑ x / n| ≤ ((1 + u)^(H + 2) - 1) ∑ |x| / n + η`.
* `softmax_state`: the softmax state ends as the row's exact maximum and a sum within
  `ρ^(T + kv + ktx) - 1` relative error, `ρ = (1 + u)² (1 + εE + n ηE + ηm)`.
* `softmax_out`: each float32 output `y_p` is within
  `((1 + u)² (1 + εE) / (1 - θ) - 1) y_p + (1 + u)² ηE / (1 - θ) + ηm` of the exact softmax.
  A 16-bit output adds its conversion with `round_out`.
-/

noncomputable section

namespace ErrBounds

open Finset

theorem lsum_id (L : List ℝ) : lsum (fun y => y) L = L.sum := by
  induction L with
  | nil => simp
  | cons y L ih => simp [ih]

variable {u : ℝ} {add : ℝ → ℝ → ℝ}

theorem rowsum_err (hu : 0 ≤ u) (ha : RelAdd u add) (x : ℕ → ℝ) (n shift kv ktx S T : ℕ) (hS : 0 < S)
    (hT : n + shift ≤ T * S * 2 ^ ktx * 2 ^ kv) :
    |fsum add (rowPlan x n shift kv ktx S T) - ∑ p ∈ range n, x p| ≤
      ((1 + u) ^ (T + kv + ktx + (if S = 1 then 0 else S)) - 1) * ∑ p ∈ range n, |x p| := by
  have h := fsum_err hu ha (rowPlan x n shift kv ktx S T)
  rw [← lsum_id, plan_sum (fun y => y) x n shift kv ktx S T hS hT,
    plan_sum (fun y => |y|) x n shift kv ktx S T hS hT] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun p _ => abs_nonneg _))
  linarith [pow_mono_of_nonneg hu (rowPlan_height x n shift kv ktx S T)]

theorem rowmean_err (hu : 0 ≤ u) (ha : RelAdd u add) {η : ℝ} {mul : ℝ → ℝ → ℝ} (hm : RelMul u η mul)
    (x : ℕ → ℝ) (n shift kv ktx S T : ℕ) (hS : 0 < S) (hT : n + shift ≤ T * S * 2 ^ ktx * 2 ^ kv)
    (hn : 0 < n) {r : ℝ} (hr : |r - 1 / (n : ℝ)| ≤ u / n) :
    |mul (fsum add (rowPlan x n shift kv ktx S T)) r - (∑ p ∈ range n, x p) / n| ≤
      ((1 + u) ^ (T + kv + ktx + (if S = 1 then 0 else S) + 2) - 1) * ((∑ p ∈ range n, |x p|) / n) + η := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := fmean_err hu ha hm hn' hr (rowPlan x n shift kv ktx S T)
  rw [← lsum_id, plan_sum (fun y => y) x n shift kv ktx S T hS hT,
    plan_sum (fun y => |y|) x n shift kv ktx S T hS hT] at h
  refine h.trans (by
    have hA : 0 ≤ (∑ p ∈ range n, |x p|) / n := by positivity
    have := pow_mono_of_nonneg hu (Nat.add_le_add_right (rowPlan_height x n shift kv ktx S T) 2)
    nlinarith)

variable {ex : ℝ → ℝ} {o : SMOps} {εE ηE ηm : ℝ}

/-- The exact softmax denominator for the reference `m`. -/
def den (ex : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) (m : ℝ) : ℝ := ∑ p ∈ range n, ex (x p - m)

theorem softmax_state (x : ℕ → ℝ) (n shift kv ktx T : ℕ) (hn : 0 < n)
    (hT : n + shift ≤ T * 1 * 2 ^ ktx * 2 ^ kv)
    (H : SMHyp ex o u εE ηE ηm (fun y => ∃ p < n, x p = y)) :
    ∃ m s, fstate o (rowPlan x n shift kv ktx 1 T) = some (m, s) ∧ (∃ p < n, x p = m) ∧
      (∀ p < n, x p ≤ m) ∧
      |s - den ex x n m| ≤ (rho u εE ηE ηm n ^ (T + kv + ktx) - 1) * den ex x n m := by
  set P := rowPlan x n shift kv ktx 1 T
  have hmem := plan_mem x n shift kv ktx 1 T Nat.one_pos hT
  have hlen := plan_length x n shift kv ktx 1 T Nat.one_pos hT
  have hG := plan_good (N := (n : ℝ)) H P (fun y hy => (hmem y).1 hy) hlen.le
  have hρ := rho_ge_one H.hu H.hεE H.hηE H.hηm (Nat.cast_nonneg n)
  have hht : P.height ≤ T + kv + ktx := by simpa using rowPlan_height x n shift kv ktx 1 T
  match hst : fstate o P, hG with
  | none, hG =>
    exfalso
    simp only [Good] at hG
    have := (hmem (x 0)).2 ⟨0, hn, rfl⟩
    rw [hG] at this; simp at this
  | some (m, s), ⟨hm, hmax, hs⟩ =>
    have he : esum ex m P.elems = den ex x n m := by
      unfold esum den; exact plan_sum (fun y => ex (y - m)) x n shift kv ktx 1 T Nat.one_pos hT
    refine ⟨m, s, rfl, (hmem m).1 hm, fun p hp => hmax _ ((hmem _).2 ⟨p, hp, rfl⟩), ?_⟩
    rw [he] at hs
    refine hs.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · linarith [pow_le_pow_right₀ hρ hht]
    · rw [← he]; exact esum_nonneg H.hex m _

theorem softmax_out (x : ℕ → ℝ) (n shift kv ktx T : ℕ) (hn : 0 < n)
    (hT : n + shift ≤ T * 1 * 2 ^ ktx * 2 ^ kv)
    (H : SMHyp ex o u εE ηE ηm (fun y => ∃ p < n, x p = y))
    {mul : ℝ → ℝ → ℝ} {rcp : ℝ → ℝ} (hmul : RelMul u ηm mul)
    (hrcp : ∀ a, 0 < a → |rcp a - 1 / a| ≤ u / a)
    (hθ1 : rho u εE ηE ηm n ^ (T + kv + ktx) - 1 < 1) :
    ∃ m s, fstate o (rowPlan x n shift kv ktx 1 T) = some (m, s) ∧ (∀ p < n, x p ≤ m) ∧
      ∀ p < n, |mul (o.E (x p) m) (rcp s) - ex (x p - m) / den ex x n m| ≤
        ((1 + u) ^ 2 * (1 + εE) / (1 - (rho u εE ηE ηm n ^ (T + kv + ktx) - 1)) - 1) *
            (ex (x p - m) / den ex x n m) +
          (1 + u) ^ 2 * ηE / (1 - (rho u εE ηE ηm n ^ (T + kv + ktx) - 1)) + ηm := by
  obtain ⟨m, s, hst, ⟨p0, hp0, hpm⟩, hmax, hs⟩ := softmax_state x n shift kv ktx T hn hT H
  refine ⟨m, s, hst, hmax, fun p hp => ?_⟩
  set P := rowPlan x n shift kv ktx 1 T
  have hmem := plan_mem x n shift kv ktx 1 T Nat.one_pos hT
  have he : esum ex m P.elems = den ex x n m := by
    unfold esum den; exact plan_sum (fun y => ex (y - m)) x n shift kv ktx 1 T Nat.one_pos hT
  have hρ := rho_ge_one H.hu H.hεE H.hηE H.hηm (Nat.cast_nonneg n)
  have hθ0 : 0 ≤ rho u εE ηE ηm n ^ (T + kv + ktx) - 1 := by linarith [one_le_pow₀ (n := T + kv + ktx) hρ]
  have hG : Good ex (rho u εE ηE ηm n ^ (T + kv + ktx) - 1) P.elems (some (m, s)) := by
    refine ⟨(hmem m).2 ⟨p0, hp0, hpm⟩, fun y hy => ?_, by rw [he]; exact hs⟩
    obtain ⟨q, hq, rfl⟩ := (hmem y).1 hy
    exact hmax q hq
  have k := out_err H hmul hrcp hθ0 hθ1 hG ((hmem (x p)).2 ⟨p, hp, rfl⟩) (fun y hy => (hmem y).1 hy)
  rwa [he] at k

end ErrBounds

end
