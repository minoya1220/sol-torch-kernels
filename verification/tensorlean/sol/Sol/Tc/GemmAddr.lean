import Sol.Tc.GemmCtaSound
import Reconstruct.TermEquiv

/-! # The GEMM's copy addresses

Each copy's shared and global addresses, by thread and place, as the checker recorded them, with
the launch's values: 16-byte aligned, and one 16-byte chunk of shared memory for each thread and
stage chunk (checked by the kernel). -/

namespace Sol.Tc.GemmAddr
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.GemmRun Sol.Tc.GemmPos Sol.Tc.GemmInv
open PtxSem.Symbolic.Reconstruct.TermEquiv

/-- The checker's record of the copy at place `q`: its shared and global address terms and size. -/
def cpaAt (q : Nat) : Option (SymTerm × SymTerm × Int) := cpaL.lookup ((tabAt q).1.1 - 1, (tabAt q).1.2)

/-- The shared address thread `t`'s copy at place `q` writes. -/
def dstN (t q : Nat) : Nat := match cpaAt q with | some (D, _, _) => ((evalTidOnly t D).getD 0).toNat | none => 0

/-- The global address it reads. -/
def srcN (t q : Nat) : Nat := match cpaAt q with | some (_, S, _) => ((evalTidOnly t S).getD 0).toNat | none => 0

/-- Aligned, and the same chunk for the same stage chunk. -/
def alOK : Bool := (List.range 128).all fun t => (List.range 32).all fun i =>
  dstN t (cpaPos.getD i 0) % 16 == 0 && srcN t (cpaPos.getD i 0) % 16 == 0 &&
  dstN t (cpaPos.getD i 0) == dstN t (cpaPos.getD (i % 24) 0)

/-- The recorded copies: tid-only terms with values for every thread, of size 16. -/
def cpaLOK : Bool := cpaL.all fun (_, D, S, z) => z == 16 && isTidOnlyIntTerm D && isTidOnlyIntTerm S &&
  (List.range 128).all fun t => (match evalTidOnly t D with | some x => decide (0 ≤ x) | none => false) &&
    (match evalTidOnly t S with | some x => decide (0 ≤ x) | none => false)

set_option maxRecDepth 100000 in
theorem cpaLOK_ok : cpaLOK = true := by decide +kernel

/-- Every copy in the body is of 16 bytes, with a source size. -/
def sizeOK : Bool := (Sol.Tc.Gemm.flat Sol.Tc.Gemm.body).all fun g => match g.instr with
  | .cpAsync _ _ n ss => n == 16 && ss.isSome | _ => true

theorem sizeOK_ok : sizeOK = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem alOK_ok : alOK = true := by decide +kernel

/-- The 16-byte chunks of the 128 threads' 24 stage chunks. -/
def slotL : List Nat := (List.range 3072).map fun j => dstN (j / 24) (cpaPos.getD (j % 24) 0) / 16

/-- Strictly increasing. -/
def chainLt : List Nat → Bool
  | a :: b :: l => decide (a < b) && chainLt (b :: l)
  | _ => true

/-- Merge, by fuel (the kernel reduces it). -/
def merge : Nat → List Nat → List Nat → List Nat
  | 0, l₁, l₂ => l₁ ++ l₂
  | _ + 1, [], l₂ => l₂
  | _ + 1, a :: l₁, [] => a :: l₁
  | f + 1, a :: l₁, b :: l₂ => if a ≤ b then a :: merge f l₁ (b :: l₂) else b :: merge f (a :: l₁) l₂

/-- Merge sort, by depth. -/
def msort : Nat → List Nat → List Nat
  | 0, l => l
  | d + 1, l => if l.length ≤ 1 then l else
      merge l.length (msort d (l.take (l.length / 2))) (msort d (l.drop (l.length / 2)))

def slotsOK : Bool := chainLt (msort 13 slotL)

set_option maxRecDepth 100000 in
theorem slotsOK_ok : slotsOK = true := by decide +kernel

/-! ## From the checks -/

theorem merge_perm : ∀ (f : Nat) (l₁ l₂ : List Nat), (merge f l₁ l₂).Perm (l₁ ++ l₂)
  | 0, l₁, l₂ => by simp [merge]
  | _ + 1, [], l₂ => by simp [merge]
  | _ + 1, a :: l₁, [] => by simp [merge]
  | f + 1, a :: l₁, b :: l₂ => by
    simp only [merge]
    split_ifs
    · exact (merge_perm f l₁ (b :: l₂)).cons a
    · have h := (merge_perm f (a :: l₁) l₂).cons b
      refine h.trans ?_
      simpa using (List.perm_middle (a := b) (l₁ := a :: l₁) (l₂ := l₂)).symm

theorem msort_perm : ∀ (d : Nat) (l : List Nat), (msort d l).Perm l
  | 0, l => by simp [msort]
  | d + 1, l => by
    simp only [msort]
    split_ifs
    · exact List.Perm.refl l
    · refine (merge_perm _ _ _).trans ?_
      have h := ((msort_perm d (l.take (l.length / 2))).append (msort_perm d (l.drop (l.length / 2))))
      rw [List.take_append_drop] at h
      exact h

theorem chainLt_pairwise : ∀ l : List Nat, chainLt l = true → l.Pairwise (· < ·)
  | [] , _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton _ a
  | a :: b :: l, h => by
    simp only [chainLt, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := chainLt_pairwise (b :: l) h.2
    refine List.Pairwise.cons (fun c hc => ?_) ih
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hc)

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

theorem cpa_mem_idx {q : Nat} (hq : q ∈ cpaPos) : cpaPos.idxOf q < 32 ∧ cpaPos.getD (cpaPos.idxOf q) 0 = q := by
  have hlen : cpaPos.length = 32 := rfl
  have hlt := List.idxOf_lt_length_of_mem hq
  refine ⟨by omega, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_idxOf hlt]

theorem al_at {t i : Nat} (ht : t < 128) (hi : i < 32) :
    dstN t (cpaPos.getD i 0) % 16 = 0 ∧ srcN t (cpaPos.getD i 0) % 16 = 0 ∧
      dstN t (cpaPos.getD i 0) = dstN t (cpaPos.getD (i % 24) 0) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp alOK_ok t (List.mem_range.mpr ht)) i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- A copy's shared address is 16-byte aligned. -/
theorem dst_al {t q : Nat} (ht : t < 128) (hq : q ∈ cpaPos) : dstN t q % 16 = 0 := by
  obtain ⟨hi, he⟩ := cpa_mem_idx hq
  have := (al_at ht hi).1; rwa [he] at this

/-- A copy's global address is 16-byte aligned. -/
theorem src_al {t q : Nat} (ht : t < 128) (hq : q ∈ cpaPos) : srcN t q % 16 = 0 := by
  obtain ⟨hi, he⟩ := cpa_mem_idx hq
  have := (al_at ht hi).2.1; rwa [he] at this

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

end Sol.Tc.GemmAddr
