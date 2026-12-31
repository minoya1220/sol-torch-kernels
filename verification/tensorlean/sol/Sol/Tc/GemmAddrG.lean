import Sol.Tc.GemmEpiG
import Reconstruct.TermEquiv
import Sol.Tc.GemmRmG
import Sol.Tc.PolySound

/-! # The GEMM's copy addresses

Each copy's shared and global addresses, by thread and place, as the checker recorded them, with
the launch's values: 16-byte aligned, and one 16-byte chunk of shared memory for each thread and
stage chunk (checked by the kernel). -/

namespace Sol.Tc.GemmAddrG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG
open PtxSem.Symbolic.Reconstruct.TermEquiv Sol.Tc.Poly
open Checks

variable [GK] [Checks]

/-- The global address it reads, at symbol values `a`. -/
def srcN (a : Nat → Int) (t q : Nat) : Nat := (eval a (srcP t q)).toNat

theorem sizeOK_ok : sizeOK = true := by decide +kernel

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

theorem cpa_mem_idx {q : Nat} (hq : q ∈ cpaPos) : cpaPos.idxOf q < (8 * nT) ∧ cpaPos.getD (cpaPos.idxOf q) 0 = q := by
  have hlen : cpaPos.length = 8 * nT := cpa_len
  have hlt := List.idxOf_lt_length_of_mem hq
  refine ⟨by omega, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_idxOf hlt]

theorem lookup_mem' {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {a : α} {b : β},
    l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (x, y) :: l, a, b, h => by
    by_cases hx : a = x
    · subst hx; simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h; subst h; simp
    · have : (a == x) = false := by simpa using hx
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (lookup_mem' h)

end Sol.Tc.GemmAddrG
