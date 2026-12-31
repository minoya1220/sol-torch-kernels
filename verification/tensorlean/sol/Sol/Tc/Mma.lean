import PtxSem.Semantics.MmaLayout
import Sol.Tc.LdMatrix
open PtxSem.Semantics

/-! `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32` on TensorLean's concrete warp semantics
(`performCollective`). TensorLean computes `D = A·B + C` exactly (ideal arithmetic; rounding belongs
to its error analysis), each accumulator as `C + Σ_k A[r][k]·B[k][n]` summed in `k` order. When every
fragment element is a finite bf16 value and every accumulator a finite f32 value, lane `l`'s
accumulator `i` (row and column `MmaShape.cAt l i`) is that sum, A's element `(r, k)` read from the
lane and register half the ISA's fragment table names (`laneA`, `idxA`), B's `(k, n)` likewise. -/
namespace Sol.Tc

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

open Sol.ShflBfly (mapM_ok lane_mod)

/-! ## The fragment tables, inverted -/

/-- The lane holding A's element `(r, k)` of an m16n8k16 fragment. -/
def laneA (r k : Nat) : Nat := 4 * (r % 8) + k % 8 / 2
/-- Its index among the lane's eight A elements (register `idxA / 2`, half `idxA % 2`). -/
def idxA (r k : Nat) : Nat := 4 * (k / 8) + 2 * (r / 8) + k % 2
/-- The lane holding B's element `(k, n)`. -/
def laneB (k n : Nat) : Nat := 4 * n + k % 8 / 2
/-- Its index among the lane's four B elements. -/
def idxB (k n : Nat) : Nat := 2 * (k / 8) + k % 2

theorem aAt_inv : ∀ r, r < 16 → ∀ k, k < 16 →
    MmaShape.aAt .m16n8k16 true (laneA r k) (idxA r k) = (r, k) := by decide
theorem bAt_inv : ∀ k, k < 16 → ∀ n, n < 8 →
    MmaShape.bAt .m16n8k16 true (laneB k n) (idxB k n) = (k, n) := by decide

/-- Lane `l`'s accumulator `i` after the mma, from A's elements `xa lane idx`, B's `xb lane idx`
and the accumulator `xc l i`: `C + Σ_k A[r][k]·B[k][n]`, summed in `k` order. -/
def mmaAcc (xa xb xc : Nat → Nat → 𝕜) (l i : Nat) : 𝕜 :=
  (List.range 16).foldl (fun s k =>
    s + xa (laneA (MmaShape.cAt l i).1 k) (idxA (MmaShape.cAt l i).1 k) *
      xb (laneB k (MmaShape.cAt l i).2) (idxB k (MmaShape.cAt l i).2)) (xc l i)

/-! ## Loops of the semantics, when every step succeeds -/

theorem forIn_ok_of {α σ ε : Type} (f : α → σ → Except ε (ForInStep σ)) (g : α → σ → σ) :
    ∀ (xs : List α) (init : σ), (∀ x ∈ xs, ∀ s, f x s = .ok (.yield (g x s))) →
      forIn xs init f = .ok (xs.foldl (fun s x => g x s) init)
  | [], _, _ => rfl
  | x :: xs, init, h => by
    rw [List.forIn_cons, h x (by simp)]
    exact forIn_ok_of f g xs (g x init) (fun y hy s => h y (by simp [hy]) s)

theorem foldl_pair {α β γ : Type} (f : β → α → β) (g : γ → α → γ) :
    ∀ (xs : List α) (b : β) (c : γ),
      xs.foldl (fun s x => (f s.1 x, g s.2 x)) (b, c) = (xs.foldl f b, xs.foldl g c)
  | [], _, _ => rfl
  | x :: xs, b, c => foldl_pair f g xs (f b x) (g c x)

theorem foldlM_fin (F : Nat → 𝕜) :
    ∀ (ks : List Nat) (s : 𝕜) (fa fb : Nat → ExtReal 𝕜), (∀ k ∈ ks, ∃ x y : 𝕜, fa k = x ∧ fb k = y ∧ x * y = F k) →
      ks.foldlM (fun (s : ExtReal 𝕜) k => do let p ← FP.mul (fa k) (fb k); FP.add s p) (s : ExtReal 𝕜) =
        some ((ks.foldl (fun s k => s + F k) s : 𝕜) : ExtReal 𝕜)
  | [], _, _, _, _ => rfl
  | k :: ks, s, fa, fb, h => by
    obtain ⟨x, y, hx, hy, hxy⟩ := h k (by simp)
    rw [List.foldlM_cons, hx, hy]
    have hm : FP.mul (x : ExtReal 𝕜) (y : ExtReal 𝕜) = some ((x * y : 𝕜) : ExtReal 𝕜) := rfl
    have ha : FP.add (s : ExtReal 𝕜) ((x * y : 𝕜) : ExtReal 𝕜) = some ((s + x * y : 𝕜) : ExtReal 𝕜) := rfl
    simp only [hm, ha, Option.bind_eq_bind, Option.bind_some, bind, pure]
    rw [hxy]
    exact foldlM_fin F ks (s + F k) fa fb (fun k' hk' => h k' (by simp [hk']))

/-! ## The semantics' fragment arrays

The semantics gathers the warp's A and B elements into a 16x16 and a 16x8 array, lane by lane. Which
lane and element lands in each cell is a finite fact, decided once with the elements replaced by
their `(lane, index)` tags (`fillA_tags`), then carried to any values by `Array.map`
(`fold_map`). -/

/-- Lane `l`'s writes of its elements `e l i` (`i < n`) into the cells `at l i` of a 2-D array. -/
def fill {β : Type} (at_ : Nat → Nat → Nat × Nat) (n : Nat) (e : Nat → Nat → β) (A : Array (Array β))
    (l : Nat) : Array (Array β) :=
  (List.range n).foldl (fun A i => A.modify (at_ l i).1 (fun x => x.set! (at_ l i).2 (e l i))) A

/-- Map every cell of a 2-D array. -/
def map2 {β γ : Type} (g : β → γ) (A : Array (Array β)) : Array (Array γ) := A.map (·.map g)

theorem map2_modify_set {β γ : Type} (g : β → γ) (A : Array (Array β)) (r c : Nat) (v : β) :
    map2 g (A.modify r (fun x => x.set! c v)) = (map2 g A).modify r (fun x => x.set! c (g v)) := by
  unfold map2
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.getElem_map, Array.getElem_modify]
    split <;> simp

theorem fill_map {β γ : Type} (g : β → γ) (at_ : Nat → Nat → Nat × Nat) (n : Nat) (e : Nat → Nat → β)
    (A : Array (Array β)) (l : Nat) :
    map2 g (fill at_ n e A l) = fill at_ n (fun l i => g (e l i)) (map2 g A) l := by
  unfold fill
  generalize List.range n = is
  induction is generalizing A with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons]
    rw [ih, map2_modify_set]

theorem fold_map {β γ : Type} (g : β → γ) (at_ : Nat → Nat → Nat × Nat) (n : Nat) (e : Nat → Nat → β) :
    ∀ (ls : List Nat) (A : Array (Array β)),
      map2 g (ls.foldl (fill at_ n e) A) = ls.foldl (fill at_ n (fun l i => g (e l i))) (map2 g A)
  | [], _ => rfl
  | l :: ls, A => by
    simp only [List.foldl_cons]
    rw [fold_map g at_ n e ls, fill_map]

theorem map2_get {β γ : Type} [Inhabited β] [Inhabited γ] (g : β → γ) (hg : g default = default)
    (A : Array (Array β)) (r k : Nat) : ((map2 g A)[r]!)[k]! = g ((A[r]!)[k]!) := by
  unfold map2
  simp only [getElem!_def, Array.getElem?_map]
  cases A[r]? with
  | none =>
    show ((#[] : Array γ)[k]?).getD default = g (((#[] : Array β)[k]?).getD default)
    simp [hg]
  | some x =>
    simp only [Option.map_some, Option.getD_some, Array.getElem?_map]
    cases x[k]? <;> simp [hg]

/-- The tag of A's element `(r, k)`: the lane and index that hold it. -/
def tagA : Array (Array (Option (Nat × Nat))) :=
  Array.ofFn (n := 16) fun r => Array.ofFn (n := 16) fun k => some (laneA r k, idxA r k)

/-- The tag of B's element `(k, n)`. -/
def tagB : Array (Array (Option (Nat × Nat))) :=
  Array.ofFn (n := 16) fun k => Array.ofFn (n := 8) fun n => some (laneB k n, idxB k n)

theorem fillA_tags :
    (List.range 32).foldl (fill (MmaShape.aAt .m16n8k16 true) 8 fun l i => some (l, i))
      (Array.replicate 16 (Array.replicate 16 none)) = tagA := by decide +kernel

theorem fillB_tags :
    (List.range 32).foldl (fill (MmaShape.bAt .m16n8k16 true) 4 fun l i => some (l, i))
      (Array.replicate 16 (Array.replicate 8 none)) = tagB := by decide +kernel

theorem tagA_get : ∀ r, r < 16 → ∀ k, k < 16 → (tagA[r]!)[k]! = some (laneA r k, idxA r k) := by decide +kernel
theorem tagB_get : ∀ k, k < 16 → ∀ n, n < 8 → (tagB[k]!)[n]! = some (laneB k n, idxB k n) := by decide +kernel

/-- A tag's value. -/
def tagVal (x : Nat → Nat → 𝕜) : Option (Nat × Nat) → ExtReal 𝕜
  | none => ⊥
  | some (l, i) => (x l i : ExtReal 𝕜)

theorem fillA_get (xa : Nat → Nat → 𝕜) (r k : Nat) (hr : r < 16) (hk : k < 16) :
    (((List.range 32).foldl (fill (MmaShape.aAt .m16n8k16 true) 8 fun l i => (xa l i : ExtReal 𝕜))
      (Array.replicate 16 (Array.replicate 16 ⊥)))[r]!)[k]! = (xa (laneA r k) (idxA r k) : ExtReal 𝕜) := by
  have h := fold_map (tagVal xa) (MmaShape.aAt .m16n8k16 true) 8 (fun l i => some (l, i)) (List.range 32)
    (Array.replicate 16 (Array.replicate 16 none))
  have hi : map2 (tagVal xa) (Array.replicate 16 (Array.replicate 16 none)) =
      Array.replicate 16 (Array.replicate 16 ⊥) := by simp [map2, tagVal]
  simp only [tagVal, hi] at h
  rw [← h, map2_get (tagVal xa) rfl, fillA_tags, tagA_get r hr k hk]
  rfl

theorem fillB_get (xb : Nat → Nat → 𝕜) (k n : Nat) (hk : k < 16) (hn : n < 8) :
    (((List.range 32).foldl (fill (MmaShape.bAt .m16n8k16 true) 4 fun l i => (xb l i : ExtReal 𝕜))
      (Array.replicate 16 (Array.replicate 8 ⊥)))[k]!)[n]! = (xb (laneB k n) (idxB k n) : ExtReal 𝕜) := by
  have h := fold_map (tagVal xb) (MmaShape.bAt .m16n8k16 true) 4 (fun l i => some (l, i)) (List.range 32)
    (Array.replicate 16 (Array.replicate 8 none))
  have hi : map2 (tagVal xb) (Array.replicate 16 (Array.replicate 8 none)) =
      Array.replicate 16 (Array.replicate 8 ⊥) := by simp [map2, tagVal]
  simp only [tagVal, hi] at h
  rw [← h, map2_get (tagVal xb) rfl, fillB_tags, tagB_get k hk n hn]
  rfl

theorem getElem!_range_map {β : Type} [Inhabited β] (g : Nat → β) (n i : Nat) (hi : i < n) :
    ((List.range n).map g)[i]! = g i := by
  rw [getElem!_pos ((List.range n).map g) i (by simpa using hi)]
  simp


/-- `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32` for a full warp: when lane `l`'s A element
`i` (half `i % 2` of its A register `i / 2`) is the finite bf16 value `xa l i`, its B element `i` is
`xb l i`, and its accumulator `i` (C register `i`) the finite f32 value `xc l i`, every lane gets
`mmaAcc xa xb xc l i` in its D register `i`; shared memory is untouched. -/
theorem mma_perform (L : Launch 𝕜) (sh : CTAShared 𝕜) (base : Nat) (hb : base % 32 = 0)
    (w : Nat → Waiting 𝕜) (d a b c : Nat → List (Reg B32))
    (hw : ∀ l, (w l).instr = .mmaSync .m16n8k16 .bf16 (d l) (a l) (b l) (c l) false)
    (xa xb xc : Nat → Nat → 𝕜)
    (hA : ∀ l, l < 32 → ∀ i, i < 8 → ((a l)[i / 2]?).bind
      (fun r => Tc.elemOfCell .bf16 (decide (i % 2 = 1)) ((w l).th.regs.get r)) = some (xa l i : ExtReal 𝕜))
    (hB : ∀ l, l < 32 → ∀ i, i < 4 → ((b l)[i / 2]?).bind
      (fun r => Tc.elemOfCell .bf16 (decide (i % 2 = 1)) ((w l).th.regs.get r)) = some (xb l i : ExtReal 𝕜))
    (hC : ∀ l, l < 32 → ∀ i, i < 4 → ((c l)[i]?).bind
      (fun r => FP.ofVal .fp32 ((w l).th.regs.get r)) = some (xc l i : ExtReal 𝕜))
    (hd : ∀ l, (d l).length = 4) :
    performCollective L ((List.range 32).map fun l => (base + l, w l)) sh =
      .ok ((List.range 32).map (fun l => (base + l,
        ((d l).zip ((List.range 4).map fun i => (Val.num .fp32 (↑(mmaAcc xa xb xc l i) : ExtReal 𝕜) : Val 𝕜))).foldl
          (fun th x => th.set x.1 x.2) (w l).th)), sh) := by
  unfold performCollective
  simp only [List.head?_map, List.head?_range]
  rw [if_neg (by decide : ¬ (32:ℕ) = 0)]
  simp only [Option.map, Nat.add_zero]
  rw [hw 0]
  dsimp only
  have hbb : base / 32 * 32 = base := by omega
  simp only [hbb]
  rw [mapM_ok _ (fun l => (l, w l, d l, a l, b l, c l))]
  swap
  · intro l hl
    rw [find_range_map base w 32 l (List.mem_range.mp hl)]
    simp only [hw l]
    rfl
  simp only [show (WgElem.bf16 != WgElem.tf32) = true by decide, ↓reduceIte]
  have bind_ok : ∀ {α β : Type} (x : α) (f : α → Except String β), (Except.ok x >>= f) = f x :=
    fun _ _ => rfl
  rw [bind_ok]
  rw [forIn_ok_of _ (fun x s => (fill (MmaShape.aAt .m16n8k16 true) 8 (fun l i => (xa l i : ExtReal 𝕜)) s.1 x.1,
      fill (MmaShape.bAt .m16n8k16 true) 4 (fun l i => (xb l i : ExtReal 𝕜)) s.2 x.1))]
  swap
  · intro x hx s
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    have hl' : l < 32 := List.mem_range.mp hl
    dsimp only
    rw [forIn_ok_of _ (fun i A => A.modify (MmaShape.aAt .m16n8k16 true l i).1
      (fun x => x.set! (MmaShape.aAt .m16n8k16 true l i).2 (xa l i : ExtReal 𝕜)))]
    swap
    · intro i hi A
      rw [hA l hl' i (List.mem_range.mp hi)]
      rfl
    rw [bind_ok, forIn_ok_of _ (fun i B => B.modify (MmaShape.bAt .m16n8k16 true l i).1
      (fun x => x.set! (MmaShape.bAt .m16n8k16 true l i).2 (xb l i : ExtReal 𝕜)))]
    swap
    · intro i hi B
      rw [hB l hl' i (List.mem_range.mp hi)]
      rfl
    rfl
  rw [bind_ok, List.foldl_map]
  dsimp only
  rw [foldl_pair]
  dsimp only
  rw [mapM_ok _ (fun x => (base + x.1, ((d x.1).zip ((List.range 4).map fun i =>
      (Val.num .fp32 (↑(mmaAcc xa xb xc x.1 i) : ExtReal 𝕜) : Val 𝕜))).foldl
        (fun th x => th.set x.1 x.2) (w x.1).th))]
  · simp only [bind, Except.bind, pure, Except.pure, List.map_map]
    rfl
  intro x hx
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
  have hl' : l < 32 := List.mem_range.mp hl
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [mapM_ok _ (fun i => (↑(mmaAcc xa xb xc l i) : ExtReal 𝕜))]
  swap
  · intro i hi
    have hi' : i < 4 := List.mem_range.mp hi
    rw [hC l hl' i hi']
    dsimp only
    have hr : (MmaShape.cAt l i).1 < 16 := by simp [MmaShape.cAt]; omega
    have hn : (MmaShape.cAt l i).2 < 8 := by simp [MmaShape.cAt]; omega
    rw [foldlM_fin (fun k => xa (laneA (MmaShape.cAt l i).1 k) (idxA (MmaShape.cAt l i).1 k) *
      xb (laneB k (MmaShape.cAt l i).2) (idxB k (MmaShape.cAt l i).2))]
    · rfl
    · intro k hk
      have hk' : k < 16 := List.mem_range.mp hk
      exact ⟨_, _, fillA_get xa _ k hr hk', fillB_get xb k _ hk' hn, rfl⟩
  rw [bind_ok]
  obtain ⟨d0, d1, d2, d3, hdl⟩ : ∃ d0 d1 d2 d3, d l = [d0, d1, d2, d3] := by
    have h4 := hd l
    match d l, h4 with
    | [d0, d1, d2, d3], _ => exact ⟨d0, d1, d2, d3, rfl⟩
  rw [hdl]
  rfl

end Sol.Tc
