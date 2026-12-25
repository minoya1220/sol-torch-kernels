import ErrBounds.SoftmaxPlan
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The reduction kernel's plan

`rowPlan` is the order in which `inner_kernel` of `src/sol_kernels/reduction.py` (with the
merge kernel when the row is split) combines one row of `n` elements, for one reduced dim
(`n_lines = 1`):

* the team has `tx = 2 ^ ktx` lanes in each of `S` blocks (`splits` along grid y), so
  `team = S * tx`. Lane `L` of block `b` takes the windows `w = (t * S + b) * tx + L`,
  `t = 0, 1, …`, and keeps `vec = 2 ^ kv` states; state `i` folds the element at window position
  `q = w * vec + i`, which is row element `q - shift` when it lies in the row (`shift` is how
  far the row's start lies past a `vec`-aligned address). `T` bounds the windows per lane:
  any `T` with `n + shift ≤ T * S * tx * vec` covers the row.
* `merge_vec` merges the `vec` states pairwise: `mv`.
* `merge_lanes` and the shared-memory step merge the team's lanes with butterfly shuffles,
  each lane taking its own state first. Lane 0, which stores, ends with `bal ktx`: after round
  `k` it holds lanes `0 … 2^k - 1` merged, then merges the block of lanes `2^k … 2^(k+1) - 1`,
  which its partner lane `2^k` holds merged in the same order. Across warps (tx > 32) the
  same tree results (`bal_split`): each warp's lane 0 value goes through shared memory to lane
  `w` of the first warps, which merge them with the same butterfly.
* with a split, `merge_kernel` folds the blocks' states into the identity in block order.

The fused ops (softmax) run with `S = 1`, and their register cache does not change this order:
the cached windows are the lane's first ones.

`plan_sum`: summing any `φ` over the plan's elements gives `∑ p < n, φ (x p)`, so the plan folds
each row element exactly once. `rowPlan_height` bounds the height by `T + kv + ktx` plus `S`
for a split.
-/

noncomputable section

namespace ErrBounds

open Finset

/-- Lane 0's state after `k` butterfly rounds over lanes `0 … 2^k - 1`, lane `j` starting from `f j`. -/
def bal : ℕ → (ℕ → Plan) → Plan
  | 0, f => f 0
  | k + 1, f => .node (bal k f) (bal k (fun j => f (2 ^ k + j)))

/-- `merge_vec` over `2^k` states: halve, merging state `j` with state `j + 2^(k-1)`. -/
def mv : ℕ → (ℕ → Plan) → Plan
  | 0, f => f 0
  | k + 1, f => mv k (fun j => .node (f j) (f (j + 2 ^ k)))

/-- The butterfly over `2^(a+b)` lanes is the butterfly over `2^b` warps of the butterflies
over each warp's `2^a` lanes. -/
theorem bal_split (a : ℕ) : ∀ (b : ℕ) (f : ℕ → Plan),
    bal (a + b) f = bal b (fun w => bal a (fun j => f (w * 2 ^ a + j)))
  | 0, f => by simp [bal]
  | b + 1, f => by
    rw [← Nat.add_assoc, bal, bal_split a b, bal_split a b, bal]
    congr 1
    congr 1; funext w; congr 1; funext j; congr 1; rw [pow_add]; ring

/-- The windows of lane `L`, state `i`, block `b`, as the elements its chain folds. -/
def laneElems (x : ℕ → ℝ) (n shift kv ktx S T b L i : ℕ) : List ℝ :=
  (List.range T).filterMap fun t =>
    let q := ((t * S + b) * 2 ^ ktx + L) * 2 ^ kv + i
    if shift ≤ q ∧ q < n + shift then some (x (q - shift)) else none

/-- One block's plan: lane 0's state after the vector merge and the butterfly. -/
def blockPlan (x : ℕ → ℝ) (n shift kv ktx S T b : ℕ) : Plan :=
  bal ktx fun L => mv kv fun i => .chain (laneElems x n shift kv ktx S T b L i)

/-- The merge kernel: the blocks' states folded into the identity in block order. -/
def splitPlan (x : ℕ → ℝ) (n shift kv ktx S T : ℕ) : Plan :=
  (List.range S).foldl (fun acc b => .node acc (blockPlan x n shift kv ktx S T b)) (.chain [])

/-- The row's plan: one block, or the split blocks and their merge. -/
def rowPlan (x : ℕ → ℝ) (n shift kv ktx S T : ℕ) : Plan :=
  if S = 1 then blockPlan x n shift kv ktx 1 T 0 else splitPlan x n shift kv ktx S T

/-! ## Heights -/

theorem bal_height : ∀ (k : ℕ) (f : ℕ → Plan) (M : ℕ), (∀ j, (f j).height ≤ M) → (bal k f).height ≤ M + k
  | 0, f, M, h => by simpa [bal] using h 0
  | k + 1, f, M, h => by
    simp only [bal, Plan.height_node]
    have := bal_height k f M h
    have := bal_height k (fun j => f (2 ^ k + j)) M (fun j => h _)
    omega

theorem mv_height : ∀ (k : ℕ) (f : ℕ → Plan) (M : ℕ), (∀ j, (f j).height ≤ M) → (mv k f).height ≤ M + k
  | 0, f, M, h => by simpa [mv] using h 0
  | k + 1, f, M, h => by
    simp only [mv]
    have := mv_height k (fun j => .node (f j) (f (j + 2 ^ k))) (M + 1) (fun j => by
      simp only [Plan.height_node]; have := h j; have := h (j + 2 ^ k); omega)
    omega

theorem laneElems_length (x : ℕ → ℝ) (n shift kv ktx S T b L i : ℕ) :
    (laneElems x n shift kv ktx S T b L i).length ≤ T := by
  unfold laneElems
  exact (List.length_filterMap_le _ _).trans (by simp)

theorem blockPlan_height (x : ℕ → ℝ) (n shift kv ktx S T b : ℕ) :
    (blockPlan x n shift kv ktx S T b).height ≤ T + kv + ktx := by
  unfold blockPlan
  apply bal_height
  intro L
  apply mv_height
  intro i
  exact laneElems_length x n shift kv ktx S T b L i

theorem splitPlan_height (x : ℕ → ℝ) (n shift kv ktx S T : ℕ) :
    (splitPlan x n shift kv ktx S T).height ≤ T + kv + ktx + S := by
  unfold splitPlan
  have key : ∀ (bs : List ℕ) (acc : Plan) (H : ℕ), acc.height ≤ H →
      (bs.foldl (fun acc b => .node acc (blockPlan x n shift kv ktx S T b)) acc).height ≤
        max H (T + kv + ktx) + bs.length := by
    intro bs
    induction bs with
    | nil => intro acc H h; simp; omega
    | cons b bs ih =>
      intro acc H h
      simp only [List.foldl_cons, List.length_cons]
      have := ih (.node acc (blockPlan x n shift kv ktx S T b)) (max H (T + kv + ktx) + 1) (by
        simp only [Plan.height_node]; have := blockPlan_height x n shift kv ktx S T b; omega)
      omega
  have := key (List.range S) (.chain []) 0 (by simp)
  simp at this
  omega

theorem rowPlan_height (x : ℕ → ℝ) (n shift kv ktx S T : ℕ) :
    (rowPlan x n shift kv ktx S T).height ≤ T + kv + ktx + (if S = 1 then 0 else S) := by
  unfold rowPlan
  split_ifs
  · simpa using blockPlan_height x n shift kv ktx 1 T 0
  · exact splitPlan_height x n shift kv ktx S T

/-! ## Every row element exactly once -/

theorem bal_lsum (φ : ℝ → ℝ) : ∀ (k : ℕ) (f : ℕ → Plan),
    lsum φ (bal k f).elems = ∑ j ∈ range (2 ^ k), lsum φ (f j).elems
  | 0, f => by simp [bal]
  | k + 1, f => by
    simp only [bal, Plan.elems_node, lsum_append, bal_lsum φ k, pow_succ, mul_two, sum_range_add]

theorem mv_lsum (φ : ℝ → ℝ) : ∀ (k : ℕ) (f : ℕ → Plan),
    lsum φ (mv k f).elems = ∑ j ∈ range (2 ^ k), lsum φ (f j).elems
  | 0, f => by simp [mv]
  | k + 1, f => by
    simp only [mv, mv_lsum φ k, Plan.elems_node, lsum_append, sum_add_distrib, pow_succ, mul_two,
      sum_range_add]
    congr 1
    apply sum_congr rfl; intro j _; rw [Nat.add_comm]

theorem filterMap_lsum (φ : ℝ → ℝ) (c : ℕ → Prop) [DecidablePred c] (v : ℕ → ℝ) (T : ℕ) :
    lsum φ ((List.range T).filterMap fun t => if c t then some (v t) else none) =
      ∑ t ∈ range T, if c t then φ (v t) else 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [List.range_succ, List.filterMap_append, lsum_append, ih, sum_range_succ]
    by_cases h : c T <;> simp [h]

theorem sum_range_mul (f : ℕ → ℝ) (A B : ℕ) :
    ∑ q ∈ range (A * B), f q = ∑ a ∈ range A, ∑ c ∈ range B, f (a * B + c) := by
  induction A with
  | zero => simp
  | succ A ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem blockPlan_lsum (φ : ℝ → ℝ) (x : ℕ → ℝ) (n shift kv ktx S T b : ℕ) :
    lsum φ (blockPlan x n shift kv ktx S T b).elems =
      ∑ L ∈ range (2 ^ ktx), ∑ i ∈ range (2 ^ kv), ∑ t ∈ range T,
        (let q := ((t * S + b) * 2 ^ ktx + L) * 2 ^ kv + i
         if shift ≤ q ∧ q < n + shift then φ (x (q - shift)) else 0) := by
  unfold blockPlan
  rw [bal_lsum]
  apply sum_congr rfl; intro L _
  rw [mv_lsum]
  apply sum_congr rfl; intro i _
  simp only [Plan.elems_chain, laneElems]
  exact filterMap_lsum φ _ _ T

theorem splitPlan_lsum (φ : ℝ → ℝ) (x : ℕ → ℝ) (n shift kv ktx S T : ℕ) :
    lsum φ (splitPlan x n shift kv ktx S T).elems =
      ∑ b ∈ range S, lsum φ (blockPlan x n shift kv ktx S T b).elems := by
  unfold splitPlan
  have key : ∀ (m : ℕ), lsum φ ((List.range m).foldl
      (fun acc b => Plan.node acc (blockPlan x n shift kv ktx S T b)) (Plan.chain [])).elems =
      ∑ b ∈ range m, lsum φ (blockPlan x n shift kv ktx S T b).elems := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.foldl_append, sum_range_succ, ← ih]; simp
  exact key S

/-- The sum over window positions is the sum over the row. -/
theorem window_sum (h : ℕ → ℝ) (n shift Q : ℕ) (hQ : n + shift ≤ Q) :
    ∑ q ∈ range Q, (if shift ≤ q ∧ q < n + shift then h (q - shift) else 0) = ∑ p ∈ range n, h p := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hQ
  rw [show n + shift + r = shift + n + r by omega, sum_range_add, sum_range_add]
  have z1 : ∑ q ∈ range shift, (if shift ≤ q ∧ q < n + shift then h (q - shift) else 0) = 0 :=
    sum_eq_zero fun q hq => by simp at hq; simp [show ¬ shift ≤ q by omega]
  have z2 : ∑ q ∈ range r, (if shift ≤ shift + n + q ∧ shift + n + q < n + shift then
      h (shift + n + q - shift) else 0) = 0 :=
    sum_eq_zero fun q _ => by simp [show ¬ (shift + n + q < n + shift) by omega]
  rw [z1, z2]
  simp only [zero_add, add_zero]
  apply sum_congr rfl; intro p hp; simp at hp
  rw [if_pos ⟨by omega, by omega⟩, show shift + p - shift = p by omega]

/-- The plan folds every row element exactly once. -/
theorem plan_sum (φ : ℝ → ℝ) (x : ℕ → ℝ) (n shift kv ktx S T : ℕ) (hS : 0 < S)
    (hT : n + shift ≤ T * S * 2 ^ ktx * 2 ^ kv) :
    lsum φ (rowPlan x n shift kv ktx S T).elems = ∑ p ∈ range n, φ (x p) := by
  -- both forms of the plan sum the same window positions
  have core : ∀ S', 0 < S' → n + shift ≤ T * S' * 2 ^ ktx * 2 ^ kv →
      ∑ b ∈ range S', lsum φ (blockPlan x n shift kv ktx S' T b).elems = ∑ p ∈ range n, φ (x p) := by
    intro S' _ hT'
    rw [← window_sum (fun p => φ (x p)) n shift _ hT']
    rw [sum_range_mul, sum_range_mul, sum_range_mul]
    simp only [blockPlan_lsum]
    -- reorder Σ_t Σ_b Σ_L Σ_i into Σ_b Σ_L Σ_i Σ_t
    symm
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl; intro b _
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl; intro L _
    conv_lhs => rw [sum_comm]
  unfold rowPlan
  split_ifs with h1
  · subst h1
    have := core 1 Nat.one_pos hT
    simpa using this
  · rw [splitPlan_lsum]; exact core S hS hT

theorem lsum_indicator_pos {y : ℝ} : ∀ {L : List ℝ}, 0 < lsum (fun z => if z = y then 1 else 0) L → y ∈ L
  | [], h => by simp at h
  | z :: L, h => by
    simp only [lsum_cons] at h
    by_cases hz : z = y
    · simp [hz]
    · simp only [hz, if_false, zero_add] at h; exact List.mem_cons_of_mem _ (lsum_indicator_pos h)

theorem lsum_indicator_of_mem {y : ℝ} : ∀ {L : List ℝ}, y ∈ L → 0 < lsum (fun z => if z = y then 1 else 0) L
  | [], h => by simp at h
  | z :: L, h => by
    simp only [lsum_cons]
    have hn := lsum_nonneg (g := fun z => if z = y then (1:ℝ) else 0) (fun z => by split_ifs <;> norm_num) L
    rcases List.mem_cons.1 h with h | h
    · subst h; simp; linarith
    · have := lsum_indicator_of_mem h; split_ifs <;> linarith

/-- The plan's elements are exactly the row's values. -/
theorem plan_mem (x : ℕ → ℝ) (n shift kv ktx S T : ℕ) (hS : 0 < S)
    (hT : n + shift ≤ T * S * 2 ^ ktx * 2 ^ kv) (y : ℝ) :
    y ∈ (rowPlan x n shift kv ktx S T).elems ↔ ∃ p < n, x p = y := by
  have hs := plan_sum (fun z => if z = y then 1 else 0) x n shift kv ktx S T hS hT
  constructor
  · intro h
    have h1 := lsum_indicator_of_mem h
    rw [hs] at h1
    by_contra hne
    push_neg at hne
    have : ∑ p ∈ range n, (if x p = y then (1:ℝ) else 0) = 0 :=
      sum_eq_zero fun p hp => by simp at hp; simp [hne p hp]
    linarith
  · rintro ⟨p, hp, rfl⟩
    apply lsum_indicator_pos
    rw [hs]
    have : (if x p = x p then (1:ℝ) else 0) ≤ ∑ q ∈ range n, (if x q = x p then (1:ℝ) else 0) :=
      single_le_sum (f := fun q => if x q = x p then (1:ℝ) else 0) (fun q _ => by split_ifs <;> norm_num)
        (by simpa using hp)
    simp at this; linarith

theorem plan_length (x : ℕ → ℝ) (n shift kv ktx S T : ℕ) (hS : 0 < S)
    (hT : n + shift ≤ T * S * 2 ^ ktx * 2 ^ kv) :
    ((rowPlan x n shift kv ktx S T).elems.length : ℝ) = n := by
  have := plan_sum (fun _ => 1) x n shift kv ktx S T hS hT
  have e : ∀ L : List ℝ, lsum (fun _ => (1:ℝ)) L = L.length := by
    intro L; induction L with
    | nil => simp
    | cons z L ih => simp [ih]; ring
  rw [e] at this; simpa using this

end ErrBounds

end
