import Sol.TcAnyM.EventM

/-! # The recorded runs' instruction keys

At each place where the run's next instruction is not plain (`Kd.other`), its kind, its site and its
occurrence as the checker counts it (`occOf`). The same scheme as the events: a list (`evOfG`) and a
check the kernel runs that a literal list is that list (`evWG`). -/

namespace Sol.TcAnyM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc

/-- The next instruction's kind, site and occurrence, where its kind is not plain. -/
def tcInfo (c : CSt) : Option (Kd × Nat × Option Nat) :=
  if c.exited then none else
  match c.fr with
  | f :: _ => match f.dec Sol.Tc.Gemm.body with
    | some (.instr gi) => if kdOf gi.instr = .other then none
        else some (kdOf gi.instr, gi.site, occOf Sol.TcKS.GemmRunG.TL.K c.regs gi.site)
    | _ => none
  | [] => none

/-- The keyed places of `n` steps from `a`, numbering the first step `i`. -/
def evOfG (e : PureRegs → GInstr → Option PureExecResult) (d : SymTerm → Option Bool) :
    Nat → Nat → CSt → List (Nat × Kd × Nat × Option Nat)
  | 0, _, _ => []
  | n + 1, i, a =>
    let rest := match ctstep Sol.Tc.Gemm.body e d a with
      | some (a', _) => evOfG e d n (i + 1) a'
      | none => []
    match tcInfo a with
    | some x => (i, x) :: rest
    | none => rest

theorem evOfG_ge {e : PureRegs → GInstr → Option PureExecResult} {d : SymTerm → Option Bool} :
    ∀ {n i : Nat} {a : CSt} {p : Nat × Kd × Nat × Option Nat}, p ∈ evOfG e d n i a → i ≤ p.1
  | 0, i, a, p, h => by simp [evOfG] at h
  | n + 1, i, a, p, h => by
    simp only [evOfG] at h
    have hr : ∀ q ∈ (match ctstep Sol.Tc.Gemm.body e d a with
        | some (a', _) => evOfG e d n (i + 1) a'
        | none => []), i ≤ q.1 := by
      intro q hq
      split at hq
      · exact Nat.le_of_succ_le (evOfG_ge hq)
      · simp at hq
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact le_rfl
      · exact hr p h
    · exact hr p h

/-- A keyed place at `i + j` is the key of the run's state `j` steps on. -/
theorem evOfG_mem {e : PureRegs → GInstr → Option PureExecResult} {d : SymTerm → Option Bool} :
    ∀ {n i j : Nat} {a c : CSt}, j < n → cstepN Sol.Tc.Gemm.body e d j a = some c →
      ∀ x, ((i + j, x) ∈ evOfG e d n i a ↔ tcInfo c = some x)
  | 0, i, j, a, c, hj, _, _ => absurd hj (by omega)
  | n + 1, i, 0, a, c, _, hc, x => by
    simp only [cstepN, Option.some.injEq] at hc; subst hc
    simp only [evOfG, Nat.add_zero]
    have hr : ∀ q ∈ (match ctstep Sol.Tc.Gemm.body e d a with
        | some (a', _) => evOfG e d n (i + 1) a'
        | none => []), i + 1 ≤ q.1 := by
      intro q hq
      split at hq
      · exact evOfG_ge hq
      · simp at hq
    split
    · rename_i y hy
      rw [List.mem_cons]
      constructor
      · rintro (h | h)
        · simp only [Prod.mk.injEq] at h; rw [h.2]; exact hy
        · have := hr _ h; simp at this
      · intro h; rw [hy] at h; cases h; exact Or.inl rfl
    · rename_i hy
      constructor
      · intro h; have := hr _ h; simp at this
      · intro h; rw [h] at hy; cases hy
  | n + 1, i, j + 1, a, c, hj, hc, x => by
    simp only [cstepN] at hc
    split at hc
    · rename_i a' r hst
      have ih := evOfG_mem (n := n) (i := i + 1) (j := j) (a := a') (by omega) hc x
      rw [show i + 1 + j = i + (j + 1) by omega] at ih
      simp only [evOfG, hst]
      split
      · rw [List.mem_cons, ih]
        constructor
        · rintro (h | h)
          · simp only [Prod.mk.injEq] at h; omega
          · exact h
        · exact Or.inr
      · exact ih
    · cases hc

/-- The kernel's check: `n` steps from `a` reach `b`, with keyed places `ev`. -/
def evWG (e : PureRegs → GInstr → Option PureExecResult) (d : SymTerm → Option Bool) :
    Nat → Nat → CSt → List (Nat × Kd × Nat × Option Nat) → CSt → Bool
  | 0, _, a, ev, b => ev.isEmpty && cstEq a b
  | n + 1, i, a, ev, b =>
    let x := tcInfo a
    let ok := match x with
      | some y => (match ev with
        | (j, y') :: _ => j == i && y == y'
        | [] => false)
      | none => true
    ok && match ctstep Sol.Tc.Gemm.body e d a with
      | some (a', _) => evWG e d n (i + 1) a' (if x.isSome then ev.tail else ev) b
      | none => false

theorem evWG_sound {e : PureRegs → GInstr → Option PureExecResult} {d : SymTerm → Option Bool} :
    ∀ {n i : Nat} {a b : CSt} {ev : List (Nat × Kd × Nat × Option Nat)}, evWG e d n i a ev b = true →
      cstepN Sol.Tc.Gemm.body e d n a = some b ∧ evOfG e d n i a = ev
  | 0, i, a, b, ev, h => by
    simp only [evWG, Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨by rw [cstEq_eq h.2]; rfl, by rw [h.1]; rfl⟩
  | n + 1, i, a, b, ev, h => by
    simp only [evWG, Bool.and_eq_true] at h
    obtain ⟨h0, h⟩ := h
    split at h
    · rename_i a' r hst
      obtain ⟨hN, hE⟩ := evWG_sound h
      refine ⟨by simp [cstepN, hst, hN], ?_⟩
      simp only [evOfG, hst, hE]
      cases hx : tcInfo a with
      | none => simp [hx]
      | some y =>
        simp only [hx, Option.isSome_some, ite_true] at h0 ⊢
        split at h0
        · rename_i j y' t
          simp only [Bool.and_eq_true, beq_iff_eq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          rfl
        · cases h0
    · cases h

theorem evWG_append {e : PureRegs → GInstr → Option PureExecResult} {d : SymTerm → Option Bool} :
    ∀ {n k i : Nat} {a b c : CSt} {ev ev' : List (Nat × Kd × Nat × Option Nat)}, evWG e d n i a ev b = true →
      evWG e d k (i + n) b ev' c = true → evWG e d (n + k) i a (ev ++ ev') c = true
  | 0, k, i, a, b, c, ev, ev', h1, h2 => by
    simp only [evWG, Bool.and_eq_true, List.isEmpty_iff] at h1
    obtain ⟨rfl, h⟩ := h1
    rw [cstEq_eq h, Nat.zero_add]; simpa using h2
  | n + 1, k, i, a, b, c, ev, ev', h1, h2 => by
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [evWG, Bool.and_eq_true] at h1 ⊢
    obtain ⟨h0, h1⟩ := h1
    split at h1
    · rename_i a' r hst
      have ih := evWG_append h1 (by rwa [show i + 1 + n = i + (n + 1) by omega])
      try simp only [hst]
      cases hx : tcInfo a with
      | none => simp only [hx, Option.isSome_none, Bool.false_eq_true, ite_false] at ih ⊢; exact ⟨trivial, ih⟩
      | some y =>
        simp only [hx, Option.isSome_some, ite_true] at h0 ih ⊢
        cases ev with
        | nil => cases h0
        | cons p t =>
          obtain ⟨j, y'⟩ := p
          simp only [List.cons_append, List.tail_cons] at h0 ih ⊢
          exact ⟨h0, ih⟩
    · cases h1

end Sol.TcAnyM
