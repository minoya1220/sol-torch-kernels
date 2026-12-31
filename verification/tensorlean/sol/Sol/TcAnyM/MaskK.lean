/-! # The GEMM's mask for K divisible by 8 but not by 64 (standalone)

For `K = 64 T - r`, `r ∈ {8, 16, …, 56}`, the kernel (`Sol/Tc/gemm_bf16_64x64x64_st3.ptx`) runs
`T = ⌈K/64⌉` k-tiles. It adds `K - 64 T = -r` columns to A's and B's pointers, so k-tile `j` covers
global columns `64 j - r` to `64 j - r + 63`. Before the first copies every thread zeroes the shared
stages; in the first tile a thread whose 8-column chunk starts left of column 0 skips its copies
(`setp.lt.s32 %p16, %r152, 0` with `%r152 = (K - 64 T) + 8 (tid % 8)`, then `@%p16 bra $L__BB0_3`).

This file proves, on the integer formulas those instructions compute (for `0 < K < 2^31`, where the
PTX's sign-bias term is 0):
- `tiles_eq`, `off_eq`: the tile count is `T` and the column offset is `-r`;
- `skip_iff`: thread `tid` skips exactly when `8 (tid % 8) < r`;
- `tile_eq`: every element each k-tile puts in shared memory (the copied value, or the zero left there)
  is the zero-padded matrix's element at column `64 j + c`;
- `padded_sum`: the zero-padded sums over `64 T` columns equal the sums over the `K` real columns.

**Not linked to the full run.** These lemmas are about the formulas. `MaskPin.lean` checks against the
parse that the kernel holds the instructions that compute them. Neither file shows that the run
computes them, that the zeros stay in stage 0 until the first tile is read, or that the rest of
the run matches the `64 T` run: `gemm_correctT` fixes K and the row strides at `64 T`, so K
divisible by 8 but not by 64 stays unproved end to end. -/

namespace Sol.TcAnyM.Mask

/-- The tile count, PTX lines 82 to 92 (`shr`, `add`, `shr`, `and`, `setp.ne`, `setp.gt`, `selp`,
`add`), for `0 ≤ K < 2^31`: `K / 64`, plus one when `64` does not divide `K`. -/
def tilesPTX (K : Int) : Int := K / 64 + (if K ≠ 64 * (K / 64) ∧ K > -1 then 1 else 0)

/-- The column offset, `%r142 = K - 64 %r5` (PTX lines 102 and 103). -/
def offPTX (K : Int) : Int := K - 64 * tilesPTX K

/-- Whether thread `tid` skips its first-tile copies: `%r152 = %r142 + ((tid << 3) & 56) < 0`. -/
def skipPTX (K : Int) (tid : Nat) : Prop := offPTX K + 8 * ((tid % 8 : Nat) : Int) < 0

instance (K : Int) (tid : Nat) : Decidable (skipPTX K tid) := by unfold skipPTX; infer_instance

theorem tiles_eq {T r : Nat} (hT : 1 ≤ T) (hr0 : 0 < r) (hr : r < 64) :
    tilesPTX (64 * T - r) = T := by
  unfold tilesPTX
  have h1 : (64 * (T : Int) - r) / 64 = (T : Int) - 1 := by omega
  rw [h1, if_pos (by omega)]
  omega

theorem off_eq {T r : Nat} (hT : 1 ≤ T) (hr0 : 0 < r) (hr : r < 64) :
    offPTX (64 * T - r) = -(r : Int) := by
  unfold offPTX
  rw [tiles_eq hT hr0 hr]; omega

theorem skip_iff {T r : Nat} (hT : 1 ≤ T) (hr0 : 0 < r) (hr : r < 64) (tid : Nat) :
    skipPTX (64 * T - r) tid ↔ 8 * (tid % 8) < r := by
  unfold skipPTX
  rw [off_eq hT hr0 hr]; omega

variable {α : Type} [Zero α]

/-- Row `R` of a matrix with `r` zero columns added on the left. -/
def pad (r : Nat) (A : Nat → Nat → α) (R k : Nat) : α := if k < r then 0 else A R (k - r)

/-- The element k-tile `j` leaves at row `R`, tile column `c` (`c < 64`): the copied value from
global column `(K - 64 T) + 64 j + c`, unless `j = 0` and the chunk's thread skips (`tid % 8 = c / 8`),
when the pre-stored zero stays. -/
def tileVal (K : Int) (A : Nat → Nat → α) (R j c : Nat) : α :=
  if j = 0 ∧ skipPTX K (c / 8) then 0 else A R (offPTX K + 64 * j + c).toNat

/-- **Every k-tile holds the zero-padded matrix**: for `K = 64 T - r`, `r` a multiple of 8, the
element k-tile `j < T` leaves at row `R`, column `c < 64` is the padded matrix's element at column
`64 j + c`. -/
theorem tile_eq {T r : Nat} (hT : 1 ≤ T) (hr0 : 0 < r) (hr : r < 64) (h8 : r % 8 = 0)
    (A : Nat → Nat → α) (R : Nat) {j c : Nat} (hc : c < 64) :
    tileVal (64 * T - r) A R j c = pad r A R (64 * j + c) := by
  unfold tileVal pad
  rw [off_eq hT hr0 hr]
  by_cases hj : j = 0
  · subst hj
    have hs := skip_iff hT hr0 hr (c / 8)
    have hm : c / 8 % 8 = c / 8 := Nat.mod_eq_of_lt (by omega)
    rw [hm] at hs
    by_cases hcr : c < r
    · rw [if_pos ⟨rfl, hs.mpr (by omega)⟩, if_pos (by omega)]
    · rw [if_neg (fun h => absurd (hs.mp h.2) (by omega)), if_neg (by omega)]
      congr 1; omega
  · rw [if_neg (fun h => hj h.1), if_neg (by omega)]
    congr 1; omega

/-- A sum whose first `r` terms are zero. -/
theorem sum_pad_zero [Add α] (h0 : ∀ x : α, 0 + x = x) (f : Nat → α) (K : Nat) :
    ∀ r, ((List.range (r + K)).map fun k => if k < r then (0 : α) else f (k - r)).sum = ((List.range K).map f).sum
  | 0 => by simp
  | r + 1 => by
    rw [show r + 1 + K = (r + K) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      if_pos (by omega), h0, List.map_map, ← sum_pad_zero h0 f K r]
    congr 1
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_def]
    by_cases hk : k < r
    · rw [if_pos (by omega), if_pos hk]
    · rw [if_neg (by omega), if_neg hk]; congr 1; omega

/-- **The padded sums are the real sums**: over `64 T = r + K` columns, row `R` of A padded with `r`
zero columns against row `C` of B padded the same way sums to row `R` of A against row `C` of B over
the `K` real columns. -/
theorem padded_sum [Add α] [Mul α] (h0 : ∀ x : α, 0 + x = x) (hz : (0 : α) * 0 = 0)
    {T r K : Nat} (hK : 64 * T = r + K) (A B : Nat → Nat → α) (R C : Nat) :
    ((List.range (64 * T)).map fun k => pad r A R k * pad r B C k).sum =
      ((List.range K).map fun k => A R k * B C k).sum := by
  rw [hK, ← sum_pad_zero h0 (fun k => A R k * B C k) K r]
  congr 1
  apply List.map_congr_left
  intro k _
  unfold pad
  by_cases hk : k < r
  · rw [if_pos hk, if_pos hk, if_pos hk, hz]
  · rw [if_neg hk, if_neg hk, if_neg hk]

end Sol.TcAnyM.Mask
