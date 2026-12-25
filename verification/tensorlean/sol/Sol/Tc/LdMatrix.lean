import PtxSem.Semantics.MmaLayout
import Sol.ShflBfly
open PtxSem.Semantics

/-! `ldmatrix.sync.aligned.m8n8.x4.shared.b16` on TensorLean's concrete warp semantics
(`performCollective`). Lane `8 k + r` gives the shared address of row `r` of 8x8 matrix `k`; lane `l`
receives, in its register `k`, row `l / 4` of matrix `k`, columns `2 (l % 4)` and `2 (l % 4) + 1`, as
one packed pair. This is the per-step value fact that the GEMM tile step (`Sol.Tc.GemmStep`) needs. -/
namespace Sol.Tc

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

open Sol.ShflBfly (mapM_ok lane_mod)

theorem find_range_map {β : Type} (base : Nat) (f : Nat → β) :
    ∀ (n j : Nat), j < n →
      ((List.range n).map fun l => (base + l, f l)).find? (fun x => decide (x.1 = base + j)) =
        some (base + j, f j) := by
  intro n
  induction n with
  | zero => intro j h; omega
  | succ n ih =>
    intro j hj
    rw [List.range_succ, List.map_append, List.find?_append]
    by_cases hjn : j < n
    · rw [ih j hjn]; rfl
    · have hj' : j = n := by omega
      subst hj'
      have hnone : ((List.range j).map fun l => (base + l, f l)).find?
          (fun x => decide (x.1 = base + j)) = none := by
        rw [List.find?_eq_none]
        intro x hx
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
        have := List.mem_range.mp hl
        simp; omega
      rw [hnone]
      simp

/-- The register file after `ldmatrix`: register `k` of `ds` gets `vs[k]`. -/
def setAll (th : Thread 𝕜) (ds : List (Reg B32)) (vs : List (Val 𝕜)) : Thread 𝕜 :=
  (ds.zip vs).foldl (fun th (r, v) => th.set r v) th

/-- What lane `l` receives in register `k` of an `ldmatrix.x4` (no `.trans`), when lane `j`'s row
holds `V j c` at its column `c`: row `l / 4` of matrix `k` (lane `8 k + l / 4`'s row), columns
`2 (l % 4)` and one more. -/
def ldx4Val (V : Nat → Nat → Val 𝕜) (l k : Nat) : Val 𝕜 :=
  .pair (V (8 * k + l / 4) (2 * (l % 4))) (V (8 * k + l / 4) (2 * (l % 4) + 1))

/-- `ldmatrix.sync.aligned.m8n8.x4.shared.b16` for a full warp: lane `j` names, through its address
operand, the 16-byte aligned shared row `p j` (not an mbarrier), whose 16-bit column `c` holds
`V j c`. Every lane `l` gets `ldx4Val V l k` in its `k`-th destination register; shared memory is
untouched. -/
theorem ldmatrix_x4_perform (L : Launch 𝕜) (sh : CTAShared 𝕜) (base : Nat) (hb : base % 32 = 0)
    (w : Nat → Waiting 𝕜) (ds : Nat → List (Reg B32)) (a : Nat → Address B32)
    (hw : ∀ l, (w l).instr = .ldmatrix false (ds l) (a l)) (hlen : ∀ l, (ds l).length = 4)
    (q p : Nat → Nat) (V : Nat → Nat → Val 𝕜)
    (hq : ∀ j, j < 32 → (w j).th.addr? (a j) = some (q j))
    (hp : ∀ j, j < 32 → L.sharedCell (base + j) false (q j) = some (p j))
    (hal : ∀ j, j < 32 → p j % 16 = 0)
    (hmb : ∀ j, j < 32 → sh.mbarIn (p j) 16 = false)
    (hv : ∀ j, j < 32 → ∀ c, c < 8 → sh.shared.load (p j + 2 * c) .w16 = some (V j c)) :
    performCollective L ((List.range 32).map fun l => (base + l, w l)) sh =
      .ok ((List.range 32).map (fun l => (base + l,
        setAll (w l).th (ds l) ((List.range 4).map (ldx4Val V l)))), sh) := by
  unfold performCollective
  simp only [List.head?_map, List.head?_range]
  rw [if_neg (by decide : ¬ (32:ℕ) = 0)]
  simp only [Option.map, Nat.add_zero]
  rw [hw 0]
  dsimp only
  rw [mapM_ok _ (fun x => (x.1, setAll x.2.th (ds (x.1 % 32)) ((List.range 4).map (ldx4Val V (x.1 % 32)))))]
  · simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, and_true]
    rw [List.map_map]
    apply List.map_congr_left
    intro l hl
    simp [lane_mod base l hb (List.mem_range.mp hl)]
  · intro x hxm
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hxm
    have hl' : l < 32 := List.mem_range.mp hl
    simp only [hw l, hlen l, lane_mod base l hb hl']
    rw [mapM_ok _ (ldx4Val V l)]
    · rfl
    · intro k hk
      have hk' : k < 4 := List.mem_range.mp hk
      have hr : l / 4 < 8 := by omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hj : 8 * k + l / 4 < 32 := by omega
      have hbb : base / 32 * 32 = base := by omega
      simp only [hbb, Nat.add_assoc, find_range_map base w 32 (8 * k + l / 4) hj, hw, hq _ hj, hp _ hj,
        hal _ hj, hmb _ hj]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true, pure_bind,
        hv _ hj _ (by omega : 2 * (l % 4) < 8), hv _ hj _ (by omega : 2 * (l % 4) + 1 < 8)]
      rfl

end Sol.Tc
