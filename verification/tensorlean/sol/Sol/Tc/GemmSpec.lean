import Sol.Tc.Lockstep
import Sol.Tc.GemmLayout
open PtxSem.Semantics

/-! Definitions for the GEMM k-step theorem (`Sol.Tc.GemmStep`): the lanes' row addresses, the tile
values a row reads, the fragment elements by the ISA's tables, and the k-step's tile product. -/
namespace Sol.Tc.Gemm

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Lane `l`'s `%r667` at a k-step of stage `s` (warp `w`): A's row address before the k-step
offset, as the loop's tail computes it (`%r1` is the shared base, 0 in a CTA of its own). -/
def aAddr (w s l : Nat) : Nat := 8192 * s + 2048 * (w % 2) + 128 * (l % 16) + 16 * (l / 16)

/-- Lane `l`'s `%r666`: B's row address. -/
def bAddr (w s l : Nat) : Nat :=
  24576 + 8192 * s + 1024 * (w / 2 % 2) + 128 * (l % 8) + 16 * (l / 8 % 2) + 2048 * (l / 16)


/-- What lane `j`'s row at shared address `P j` holds at column `c`, by the tile hypothesis. -/
def tileV (A : Nat → Nat → 𝕜) (base : Nat) (P : Nat → Nat) (j c : Nat) : Val 𝕜 :=
  .num .bf16 (A (swz (P j + 2 * c - base) / 128) (swz (P j + 2 * c - base) % 128 / 2) : ExtReal 𝕜)

/-- A's fragment element `e` of lane `l` for warp `w`'s A fragment `i` at k-step `kst`, read from
the tile at its place in the ISA's table. -/
def fragA (A : Nat → Nat → 𝕜) (w i kst l e : Nat) : 𝕜 :=
  A (rowOf w i (MmaShape.aAt .m16n8k16 true l e).1) (16 * kst + (MmaShape.aAt .m16n8k16 true l e).2)

/-- B's fragment element `e` of lane `l` for warp `w`'s B fragment `j` at k-step `kst` (`Bt` is `Bᵀ`). -/
def fragB (Bt : Nat → Nat → 𝕜) (w j kst l e : Nat) : 𝕜 :=
  Bt (colOf w j (MmaShape.bAt .m16n8k16 true l e).2) (16 * kst + (MmaShape.bAt .m16n8k16 true l e).1)


/-- The tile product of one k-step for C's element `(m, n)`: `Σ_k A[m][16 kst + k] · B[16 kst + k][n]`,
summed in `k` order (as the semantics' `mma` does). -/
def kstepSum (A Bt : Nat → Nat → 𝕜) (kst m n : Nat) : 𝕜 :=
  (List.range 16).foldl (fun s k => s + A m (16 * kst + k) * Bt n (16 * kst + k)) 0

theorem foldl_congr_range {β : Type} (f g : β → Nat → β) (n : Nat) (h : ∀ s k, k < n → f s k = g s k) (b : β) :
    (List.range n).foldl f b = (List.range n).foldl g b := by
  have : ∀ (ks : List Nat), (∀ k ∈ ks, k < n) → ∀ b, ks.foldl f b = ks.foldl g b := by
    intro ks
    induction ks with
    | nil => intro _ _; rfl
    | cons k ks ih =>
      intro hk b
      simp only [List.foldl_cons]
      rw [h b k (hk k (by simp)), ih (fun k' hk' => hk k' (by simp [hk']))]
  exact this _ (fun k hk => List.mem_range.mp hk) b

/-- The mma of warp `w`'s A fragment `i` and B fragment `j` at k-step `kst`, from zero accumulators:
lane `l`'s accumulator `e` is the k-step's tile product at its row and column. -/
theorem mmaAcc_frag (A Bt : Nat → Nat → 𝕜) (w i j kst l e : Nat) (hl : l < 32) (he : e < 4) :
    mmaAcc (fragA A w i kst) (fragB Bt w j kst) (fun _ _ => 0) l e =
      kstepSum A Bt kst (rowOf w i (MmaShape.cAt l e).1) (colOf w j (MmaShape.cAt l e).2) := by
  unfold mmaAcc kstepSum
  have hr : (MmaShape.cAt l e).1 < 16 := by simp [MmaShape.cAt]; omega
  have hn : (MmaShape.cAt l e).2 < 8 := by simp [MmaShape.cAt]; omega
  apply foldl_congr_range
  intro s k hk
  simp only [fragA, fragB, aAt_inv _ hr k hk, bAt_inv k hk _ hn]

end Sol.Tc.Gemm

namespace Sol.Tc.Gemm

/-- What the tile lemma needs of the swizzle at offset `x`: it is its own inverse there, and an even
offset is an element's. -/
def SwzInv (x : Nat) : Prop :=
  swz (128 * (swz x / 128) + 2 * (swz x % 128 / 2)) = x ∧ swz x / 128 < 64 ∧ swz x % 128 / 2 < 64

instance (x : Nat) : Decidable (SwzInv x) := by unfold SwzInv; infer_instance

theorem swz_inv0 : ∀ x, 0 ≤ x → x < 512 → x % 2 = 0 → SwzInv x := by decide +kernel
theorem swz_inv1 : ∀ x, 512 ≤ x → x < 1024 → x % 2 = 0 → SwzInv x := by decide +kernel
theorem swz_inv2 : ∀ x, 1024 ≤ x → x < 1536 → x % 2 = 0 → SwzInv x := by decide +kernel
theorem swz_inv3 : ∀ x, 1536 ≤ x → x < 2048 → x % 2 = 0 → SwzInv x := by decide +kernel
theorem swz_inv4 : ∀ x, 2048 ≤ x → x < 2560 → x % 2 = 0 → SwzInv x := by decide +kernel
theorem swz_inv5 : ∀ x, 2560 ≤ x → x < 3072 → x % 2 = 0 → SwzInv x := by decide +kernel
theorem swz_inv6 : ∀ x, 3072 ≤ x → x < 3584 → x % 2 = 0 → SwzInv x := by decide +kernel
theorem swz_inv7 : ∀ x, 3584 ≤ x → x < 4096 → x % 2 = 0 → SwzInv x := by decide +kernel
theorem swz_inv8 : ∀ x, 4096 ≤ x → x < 4608 → x % 2 = 0 → SwzInv x := by decide +kernel
theorem swz_inv9 : ∀ x, 4608 ≤ x → x < 5120 → x % 2 = 0 → SwzInv x := by decide +kernel
theorem swz_inv10 : ∀ x, 5120 ≤ x → x < 5632 → x % 2 = 0 → SwzInv x := by decide +kernel
theorem swz_inv11 : ∀ x, 5632 ≤ x → x < 6144 → x % 2 = 0 → SwzInv x := by decide +kernel
theorem swz_inv12 : ∀ x, 6144 ≤ x → x < 6656 → x % 2 = 0 → SwzInv x := by decide +kernel
theorem swz_inv13 : ∀ x, 6656 ≤ x → x < 7168 → x % 2 = 0 → SwzInv x := by decide +kernel
theorem swz_inv14 : ∀ x, 7168 ≤ x → x < 7680 → x % 2 = 0 → SwzInv x := by decide +kernel
theorem swz_inv15 : ∀ x, 7680 ≤ x → x < 8192 → x % 2 = 0 → SwzInv x := by decide +kernel

theorem swz_inv : ∀ x, x < 8192 → x % 2 = 0 → SwzInv x := by
  intro x h1 h2
  rcases (show x / 512 = 0 ∨ x / 512 = 1 ∨ x / 512 = 2 ∨ x / 512 = 3 ∨ x / 512 = 4 ∨ x / 512 = 5 ∨ x / 512 = 6 ∨ x / 512 = 7 ∨ x / 512 = 8 ∨ x / 512 = 9 ∨ x / 512 = 10 ∨ x / 512 = 11 ∨ x / 512 = 12 ∨ x / 512 = 13 ∨ x / 512 = 14 ∨ x / 512 = 15 by omega) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact swz_inv0 x (by omega) (by omega) h2
  · exact swz_inv1 x (by omega) (by omega) h2
  · exact swz_inv2 x (by omega) (by omega) h2
  · exact swz_inv3 x (by omega) (by omega) h2
  · exact swz_inv4 x (by omega) (by omega) h2
  · exact swz_inv5 x (by omega) (by omega) h2
  · exact swz_inv6 x (by omega) (by omega) h2
  · exact swz_inv7 x (by omega) (by omega) h2
  · exact swz_inv8 x (by omega) (by omega) h2
  · exact swz_inv9 x (by omega) (by omega) h2
  · exact swz_inv10 x (by omega) (by omega) h2
  · exact swz_inv11 x (by omega) (by omega) h2
  · exact swz_inv12 x (by omega) (by omega) h2
  · exact swz_inv13 x (by omega) (by omega) h2
  · exact swz_inv14 x (by omega) (by omega) h2
  · exact swz_inv15 x (by omega) (by omega) h2

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The tile hypothesis in the form the spec states it (element `(m, k)` at its swizzled place)
gives the form the proof reads it in (the element at each shared address of the stage). -/
theorem tile_at (sh : CTAShared 𝕜) (T : Nat → Nat → 𝕜) (base : Nat) (hbase : base % 2 = 0)
    (H : ∀ m, m < 64 → ∀ k, k < 64 → sh.shared.load (base + swz (128 * m + 2 * k)) .w16 =
      some (.num .bf16 (T m k : ExtReal 𝕜))) :
    ∀ p, base ≤ p → p < base + 8192 → p % 2 = 0 → sh.shared.load p .w16 =
      some (.num .bf16 (T (swz (p - base) / 128) (swz (p - base) % 128 / 2) : ExtReal 𝕜)) := by
  intro p h1 h2 h3
  obtain ⟨hx, hm, hk⟩ := swz_inv (p - base) (by omega) (by omega)
  have := H _ hm _ hk
  rw [hx, show base + (p - base) = p by omega] at this
  exact this

/-- The warp, lane, mma and accumulator that hold C's element `(m, n)` of the CTA tile. -/
def cOwner (m n : Nat) : Nat × Nat × Nat × Nat :=
  (2 * (n % 16 / 8) + m % 32 / 16, 4 * (m % 16 % 8) + n % 8 / 2, 4 * (m / 32) + n / 16, 2 * (m % 16 / 8) + n % 8 % 2)

/-- The element of the CTA tile that accumulator `e` of mma `q` of lane `l` of warp `w` holds. -/
def cElemOf (w l q e : Nat) : Nat × Nat :=
  (rowOf w (q / 4) (MmaShape.cAt l e).1, colOf w (q % 4) (MmaShape.cAt l e).2)

/-- Every element of the CTA's 64x64 tile of C is one accumulator of one lane of one warp... -/
theorem cOwner_spec : ∀ m, m < 64 → ∀ n, n < 64 →
    (cOwner m n).1 < 4 ∧ (cOwner m n).2.1 < 32 ∧ (cOwner m n).2.2.1 < 8 ∧ (cOwner m n).2.2.2 < 4 ∧
    cElemOf (cOwner m n).1 (cOwner m n).2.1 (cOwner m n).2.2.1 (cOwner m n).2.2.2 = (m, n) := by
  decide +kernel

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 10000 in
/-- ... and of no other: each accumulator's element is in the tile and owned by that accumulator. -/
theorem cElemOf_spec : ∀ w, w < 4 → ∀ l, l < 32 → ∀ q, q < 8 → ∀ e, e < 4 →
    (cElemOf w l q e).1 < 64 ∧ (cElemOf w l q e).2 < 64 ∧
    (cOwner (cElemOf w l q e).1 (cElemOf w l q e).2).1 = w ∧
    (cOwner (cElemOf w l q e).1 (cElemOf w l q e).2).2.1 = l ∧
    (cOwner (cElemOf w l q e).1 (cElemOf w l q e).2).2.2.1 = q ∧
    (cOwner (cElemOf w l q e).1 (cElemOf w l q e).2).2.2.2 = e := by
  decide +kernel

end Sol.Tc.Gemm
