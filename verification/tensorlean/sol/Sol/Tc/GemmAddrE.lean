import Sol.Tc.GemmCtaSoundE
import Sol.Tc.GemmAddrG
import Reconstruct.TermEquiv
import Sol.Tc.GemmRmE
import Sol.Tc.RowTest

/-! # The GEMM's copy addresses

Each copy's shared and global addresses, by thread and place, as the checker recorded them, with
the launch's values: 16-byte aligned, and one 16-byte chunk of shared memory for each thread and
stage chunk (checked by the kernel). -/

namespace Sol.Tc.GemmAddrE
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.GemmRunE Sol.Tc.GemmPosE Sol.Tc.GemmInvE
open Sol.Tc.GemmInvG (cpaPos keyOf)
open Sol.Tc.GemmAddrG (chainLt merge msort merge_perm msort_perm chainLt_pairwise cpa_mem_idx lookup_mem')
open PtxSem.Symbolic.Reconstruct.TermEquiv Sol.Tc.Poly PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.GemmRunG (GK nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open Checks (nT_ge nT_le KK_eq nH_le)
open ChecksE

variable [GK] [Checks] [GKE] [ChecksE]

/-- The global address it reads, at symbol values `a`. -/
def srcN (a : Nat → Int) (t q : Nat) : Nat := (eval a (srcP t q)).toNat

/-- The copy's source size: 16 where its row is inside the matrix, 0 past it. -/
def szN (a : Nat → Int) (t q : Nat) : Nat :=
  match cpaCmp t q with
  | some (p, p') => if eval a p < eval a p' then 16 else 0
  | none => 0

/-! ## From the checks -/

theorem slotL_nodup : slotL.Nodup := by
  have h := chainLt_pairwise _ slotsOK_ok
  exact ((msort_perm 13 slotL).nodup_iff).mp (h.imp (fun h => Nat.ne_of_lt h))

theorem slot_inj {j j' : Nat} (hj : j < 3072) (hj' : j' < 3072)
    (h : dstN (j / 24) (cpaPos.getD (j % 24) 0) / 16 = dstN (j' / 24) (cpaPos.getD (j' % 24) 0) / 16) :
    j = j' := by
  have hl : slotL.length = 3072 := by simp [slotL]
  have := (List.Nodup.getElem_inj_iff slotL_nodup (i := j) (j := j') (hi := by omega) (hj := by omega)).mp
    (by simp only [slotL, List.getElem_map, List.getElem_range]; exact h)
  exact this

theorem al_at {t i : Nat} (ht : t < 128) (hi : i < (8 * nT)) :
    dstN t (cpaPos.getD i 0) % 16 = 0 ∧ True ∧
      dstN t (cpaPos.getD i 0) = dstN t (cpaPos.getD (i % 24) 0) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp alOK_ok t (List.mem_range.mpr ht)) i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, trivial, h.2⟩

/-- A copy's shared address is 16-byte aligned. -/
theorem dst_al {t q : Nat} (ht : t < 128) (hq : q ∈ cpaPos) : dstN t q % 16 = 0 := by
  obtain ⟨hi, he⟩ := cpa_mem_idx hq
  have := (al_at ht hi).1; rwa [he] at this

/-- A copy's global address term: thread `t`'s polynomial, at least `0`, of 16-byte multiples. -/
theorem srcOK_of {key : Nat × Nat} {D S P : SymTerm} (h : cpaSL.lookup key = some (D, S, P))
    {t : Nat} (ht : t < 128) : ∃ p, pev (CT t) S = some p ∧ 0 ≤ (ival Bd p).1 ∧ allDvd 16 p = true := by
  have hc := List.all_eq_true.mp cpaLOK_ok _ (lookup_mem' h)
  simp only [Bool.and_eq_true] at hc
  have h2 := List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true] at h2
  have h3 := h2.1.2
  unfold srcOKp at h3
  split at h3
  · rename_i p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    exact ⟨p, hp, h3.1, h3.2⟩
  · cases h3

/-- A copy's global address is 16-byte aligned. -/
theorem src_al {a : Nat → Int} (ha : InB Bd a) {t q : Nat} (ht : t < 128) (_hq : q ∈ cpaPos) :
    srcN a t q % 16 = 0 := by
  unfold srcN srcP
  rcases hca : cpaAt q with _ | ⟨D, S, P⟩
  · simp
  · simp only
    obtain ⟨p, hp, hlo, hd⟩ := srcOK_of (key := ((tabAt 0 q).1.1 - 1, (tabAt 0 q).1.2)) hca ht
    rw [hp, Option.getD_some, eval_divBy a hd]
    have hb := ival_sound ha p
    have e := eval_divBy a hd
    have h0 : 0 ≤ eval a (divBy 16 p) := by omega
    rw [show (16 : Int) * eval a (divBy 16 p) = ((16 * (eval a (divBy 16 p)).toNat : Nat) : Int) by
      push_cast; rw [Int.toNat_of_nonneg h0], Int.toNat_natCast]
    omega

/-- A copy's source size is 16 or 0. -/
theorem szN_cases (a : Nat → Int) (t q : Nat) : szN a t q = 16 ∨ szN a t q = 0 := by
  unfold szN
  split
  · split_ifs <;> simp
  · simp

/-- Copies to different threads' or stage chunks' places write apart. -/
theorem dst_disj {t q t' q' : Nat} (ht : t < 128) (ht' : t' < 128) (hq : q ∈ cpaPos) (hq' : q' ∈ cpaPos)
    (hne : ¬ (t' = t ∧ keyOf q' = keyOf q)) : dstN t q + 16 ≤ dstN t' q' ∨ dstN t' q' + 16 ≤ dstN t q := by
  obtain ⟨hi, he⟩ := cpa_mem_idx hq
  obtain ⟨hi', he'⟩ := cpa_mem_idx hq'
  set i := cpaPos.idxOf q
  set i' := cpaPos.idxOf q'
  have h1 := al_at ht hi
  have h2 := al_at ht' hi'
  rw [he] at h1
  rw [he'] at h2
  have hk : keyOf q = (i / 8 % 3, i % 8) := rfl
  have hk' : keyOf q' = (i' / 8 % 3, i' % 8) := rfl
  -- the two chunks' slots differ
  have hslot : dstN t (cpaPos.getD (i % 24) 0) / 16 ≠ dstN t' (cpaPos.getD (i' % 24) 0) / 16 := by
    intro hs
    have hj := slot_inj (j := t * 24 + i % 24) (j' := t' * 24 + i' % 24) (by omega) (by omega)
      (by
        rw [show (t * 24 + i % 24) / 24 = t by omega, show (t * 24 + i % 24) % 24 = i % 24 by omega,
          show (t' * 24 + i' % 24) / 24 = t' by omega, show (t' * 24 + i' % 24) % 24 = i' % 24 by omega]
        exact hs)
    apply hne
    refine ⟨by omega, ?_⟩
    rw [hk, hk']
    have : i % 24 = i' % 24 := by omega
    simp only [Prod.mk.injEq]
    constructor <;> omega
  rw [h1.2.2, h2.2.2] at *
  have a1 := h1.1
  have a2 := h2.1
  rw [h1.2.2] at a1
  rw [h2.2.2] at a2
  omega

end Sol.Tc.GemmAddrE
