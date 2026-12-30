import Sol.TcAnyM.KindM

/-! # The recorded runs' events

The places of a run where a barrier, copy, commit, wait, shared or global store or shared load sits,
with its kind, as a list (`evOf`), and a check the kernel runs that a literal list is that list. -/

namespace Sol.TcAnyM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc

/-- The kinds the events list. -/
def notable : Kd → Bool
  | .other | .ldm | .mma => false
  | _ => true

/-- The events of `n` steps from `a`, numbering the first step `i`. -/
def evOf (e : PureRegs → GInstr → Option PureExecResult) (d : SymTerm → Option Bool) :
    Nat → Nat → CSt → List (Nat × Kd)
  | 0, _, _ => []
  | n + 1, i, a =>
    let rest := match ctstep Sol.Tc.Gemm.body e d a with
      | some (a', _) => evOf e d n (i + 1) a'
      | none => []
    if notable (headKd a) then (i, headKd a) :: rest else rest

theorem evOf_ge {e : PureRegs → GInstr → Option PureExecResult} {d : SymTerm → Option Bool} :
    ∀ {n i : Nat} {a : CSt} {p : Nat × Kd}, p ∈ evOf e d n i a → i ≤ p.1
  | 0, i, a, p, h => by simp [evOf] at h
  | n + 1, i, a, p, h => by
    simp only [evOf] at h
    have hr : ∀ q ∈ (match ctstep Sol.Tc.Gemm.body e d a with
        | some (a', _) => evOf e d n (i + 1) a'
        | none => []), i ≤ q.1 := by
      intro q hq
      split at hq
      · exact Nat.le_of_succ_le (evOf_ge hq)
      · simp at hq
    split_ifs at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact le_rfl
      · exact hr p h
    · exact hr p h

/-- An event at place `i + j` is the kind of the run's state `j` steps on. -/
theorem evOf_mem {e : PureRegs → GInstr → Option PureExecResult} {d : SymTerm → Option Bool} :
    ∀ {n i j : Nat} {a c : CSt}, j < n → cstepN Sol.Tc.Gemm.body e d j a = some c →
      ∀ k, ((i + j, k) ∈ evOf e d n i a ↔ notable (headKd c) = true ∧ k = headKd c)
  | 0, i, j, a, c, hj, _, _ => absurd hj (by omega)
  | n + 1, i, 0, a, c, _, hc, k => by
    simp only [cstepN, Option.some.injEq] at hc; subst hc
    simp only [evOf, Nat.add_zero]
    have hr : ∀ q ∈ (match ctstep Sol.Tc.Gemm.body e d a with
        | some (a', _) => evOf e d n (i + 1) a'
        | none => []), i + 1 ≤ q.1 := by
      intro q hq
      split at hq
      · exact evOf_ge hq
      · simp at hq
    constructor
    · intro h
      split_ifs at h with hn
      · rcases List.mem_cons.mp h with h | h
        · simp only [Prod.mk.injEq] at h; exact ⟨hn, h.2⟩
        · have := hr _ h; simp at this
      · have := hr _ h; simp at this
    · rintro ⟨hn, rfl⟩
      simp [hn]
  | n + 1, i, j + 1, a, c, hj, hc, k => by
    simp only [cstepN] at hc
    split at hc
    · rename_i a' r hst
      have ih := evOf_mem (n := n) (i := i + 1) (j := j) (a := a') (by omega) hc k
      rw [show i + 1 + j = i + (j + 1) by omega] at ih
      simp only [evOf, hst]
      split_ifs
      · rw [List.mem_cons, ih]
        constructor
        · rintro (h | h)
          · simp only [Prod.mk.injEq] at h; omega
          · exact h
        · exact Or.inr
      · exact ih
    · cases hc

/-- The kernel's check: `n` steps from `a` reach `b`, with events `ev`. -/
def evW (e : PureRegs → GInstr → Option PureExecResult) (d : SymTerm → Option Bool) :
    Nat → Nat → CSt → List (Nat × Kd) → CSt → Bool
  | 0, _, a, ev, b => ev.isEmpty && cstEq a b
  | n + 1, i, a, ev, b =>
    let k := headKd a
    let ok := if notable k then (match ev with
      | (j, k') :: _ => j == i && k == k'
      | [] => false) else true
    ok && match ctstep Sol.Tc.Gemm.body e d a with
      | some (a', _) => evW e d n (i + 1) a' (if notable k then ev.tail else ev) b
      | none => false

theorem evW_sound {e : PureRegs → GInstr → Option PureExecResult} {d : SymTerm → Option Bool} :
    ∀ {n i : Nat} {a b : CSt} {ev : List (Nat × Kd)}, evW e d n i a ev b = true →
      cstepN Sol.Tc.Gemm.body e d n a = some b ∧ evOf e d n i a = ev
  | 0, i, a, b, ev, h => by
    simp only [evW, Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨by rw [cstEq_eq h.2]; rfl, by rw [h.1]; rfl⟩
  | n + 1, i, a, b, ev, h => by
    simp only [evW, Bool.and_eq_true] at h
    obtain ⟨h0, h⟩ := h
    split at h
    · rename_i a' r hst
      obtain ⟨hN, hE⟩ := evW_sound h
      refine ⟨by simp [cstepN, hst, hN], ?_⟩
      simp only [evOf, hst, hE]
      split_ifs at h0 ⊢ with hn
      · split at h0
        · rename_i j k' t
          simp only [Bool.and_eq_true, beq_iff_eq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          rfl
        · cases h0
      · rfl
    · cases h

theorem evW_append {e : PureRegs → GInstr → Option PureExecResult} {d : SymTerm → Option Bool} :
    ∀ {n k i : Nat} {a b c : CSt} {ev ev' : List (Nat × Kd)}, evW e d n i a ev b = true →
      evW e d k (i + n) b ev' c = true → evW e d (n + k) i a (ev ++ ev') c = true
  | 0, k, i, a, b, c, ev, ev', h1, h2 => by
    simp only [evW, Bool.and_eq_true, List.isEmpty_iff] at h1
    obtain ⟨rfl, h⟩ := h1
    rw [cstEq_eq h, Nat.zero_add]; simpa using h2
  | n + 1, k, i, a, b, c, ev, ev', h1, h2 => by
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [evW, Bool.and_eq_true] at h1 ⊢
    obtain ⟨h0, h1⟩ := h1
    split at h1
    · rename_i a' r hst
      have ih := evW_append h1 (by rwa [show i + 1 + n = i + (n + 1) by omega])
      try simp only [hst]
      cases hn : notable (headKd a)
      · simp only [hn, Bool.false_eq_true, ite_false] at ih ⊢
        exact ⟨trivial, ih⟩
      · simp only [hn, ite_true] at h0 ih ⊢
        cases ev with
        | nil => cases h0
        | cons p t =>
          obtain ⟨j, k'⟩ := p
          simp only [List.cons_append, List.tail_cons] at h0 ih ⊢
          exact ⟨h0, ih⟩
    · cases h1

end Sol.TcAnyM
