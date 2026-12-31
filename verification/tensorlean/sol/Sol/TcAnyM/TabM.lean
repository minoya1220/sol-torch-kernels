import Sol.TcAnyS.TabX

/-! # The extended tables, `3 m` occurrences on

Composing the loop renaming adds the places; so `m` applications of the three-trip table shift are
the renaming by `768 m` places (and the copy source `384 m` on in its constant). -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcKS.GemmRunG

theorem rn_comp (ρ σ : Var → Var) (x : SymTerm) : rn ρ (rn σ x) = rn (ρ ∘ σ) x := by
  induction x with
  | const z => rfl
  | unknown => rfl
  | var v => rfl
  | app1 f a ih => simp only [rn, ih]
  | app2 f a b iha ihb => simp only [rn, iha, ihb]
  | app3 f a b c iha ihb ihc => simp only [rn, iha, ihb, ihc]

theorem rn_id (x : SymTerm) : rn id x = x := by
  induction x with
  | const z => rfl
  | unknown => rfl
  | var v => rfl
  | app1 f a ih => simp only [rn, ih]
  | app2 f a b iha ihb => simp only [rn, iha, ihb]
  | app3 f a b c iha ihb ihc => simp only [rn, iha, ihb, ihc]

theorem ρL_add {d₁ d₂ : Nat} (h₂ : d₂ % 16 = 0) : ρL d₁ ∘ ρL d₂ = ρL (d₁ + d₂) := by
  funext v
  cases v with
  | warpValue s p mm =>
    simp only [Function.comp, ρL]
    by_cases hm : movedW s p
    · have hm' : movedW s (p + d₂) := ⟨hm.1, by have := hm.2; omega⟩
      simp only [hm, hm', if_true, Var.warpValue.injEq, and_true, true_and]; ring
    · simp only [hm, if_false]
  | _ => rfl

theorem ρL_zero : ρL 0 = id := by
  funext v; cases v <;> simp [ρL]

theorem rn_ρL_succ (m : Nat) (x : SymTerm) : rn (ρL 768) (rn (ρL (768 * m)) x) = rn (ρL (768 * (m + 1))) x := by
  rw [rn_comp, ρL_add (by omega)]; congr 2; ring

theorem ldmX_perN {M : Nat} : ∀ (m : Nat) {s n : Nat} {A : SymTerm}, 1 ≤ n → n + 3 * m < M →
    (TLx M).ldm.lookup (s, n) = some A → (TLx M).ldm.lookup (s, n + 3 * m) = some (rn (ρL (768 * m)) A)
  | 0, s, n, A, _, _, h => by simp only [Nat.mul_zero, Nat.add_zero, ρL_zero, rn_id]; exact h
  | m + 1, s, n, A, h1, h2, h => by
    have ih := ldmX_perN m h1 (by omega) h
    rw [show n + 3 * (m + 1) = n + 3 * m + 3 by ring, ldmX_per (by omega) (by omega) ih, rn_ρL_succ]

theorem mmaX_perN {M : Nat} : ∀ (m : Nat) {s n : Nat} {As Bs Cs : List SymTerm}, 1 ≤ n → n + 3 * m < M →
    (TLx M).mma.lookup (s, n) = some (As, Bs, Cs) →
    (TLx M).mma.lookup (s, n + 3 * m) =
      some (As.map (rn (ρL (768 * m))), Bs.map (rn (ρL (768 * m))), Cs.map (rn (ρL (768 * m))))
  | 0, s, n, As, Bs, Cs, _, _, h => by
    simp only [Nat.mul_zero, Nat.add_zero, ρL_zero]
    have e : ∀ l : List SymTerm, l.map (rn id) = l := fun l => by
      induction l with | nil => rfl | cons x l ih => simp [rn_id, ih]
    rw [e, e, e]; exact h
  | m + 1, s, n, As, Bs, Cs, h1, h2, h => by
    have ih := mmaX_perN m h1 (by omega) h
    rw [show n + 3 * (m + 1) = n + 3 * m + 3 by ring, mmaX_per (by omega) (by omega) ih]
    simp only [List.map_map, Function.comp_def, rn_ρL_succ]

/-- The copy source `m` shifts on. -/
def shiftSN (m : Nat) : SymTerm → Option SymTerm
  | .app2 (.ibin .add t) X (.const c) => some (.app2 (.ibin .add t) (rn (ρL (768 * m)) X) (.const (c + 384 * m)))
  | _ => none

theorem cpaX_perN {M : Nat} : ∀ (m : Nat) {s n : Nat} {D S : SymTerm} {z : Int}, 1 ≤ n → n + 3 * (m + 1) < M →
    (TLx M).cpa.lookup (s, n) = some (D, S, z) → (shiftS S).isSome →
    ∃ S', shiftSN (m + 1) S = some S' ∧
      (TLx M).cpa.lookup (s, n + 3 * (m + 1)) = some (rn (ρL (768 * (m + 1))) D, S', z)
  | 0, s, n, D, S, z, h1, h2, h, hS0 => by
    have e := cpaX_per (M := M) h1 (by omega) h
    cases hS : shiftS S with
    | none => rw [hS] at hS0; cases hS0
    | some S1 =>
      rw [cpaSh] at e
      simp only [hS, Option.map_some] at e
      refine ⟨S1, ?_, by simpa using e⟩
      unfold shiftS at hS
      split at hS
      · simp only [Option.some.injEq] at hS; subst hS; simp [shiftSN]
      · cases hS
  | m + 1, s, n, D, S, z, h1, h2, h, hS0 => by
    obtain ⟨Sm, hSm, hl⟩ := cpaX_perN m h1 (by omega) h hS0
    have e := cpaX_per (M := M) (show 1 ≤ n + 3 * (m + 1) by omega) (by omega) hl
    simp only [cpaSh] at e
    unfold shiftSN at hSm
    split at hSm
    · rename_i t X c
      simp only [Option.some.injEq] at hSm; subst hSm
      refine ⟨_, rfl, ?_⟩
      rw [show n + 3 * (m + 1 + 1) = n + 3 * (m + 1) + 3 by ring, e]
      simp only [cpaSh, shiftS, Option.map_some, rn_ρL_succ, Option.some.injEq, Prod.mk.injEq, and_true, true_and]
      congr 2
      push_cast; ring
    · cases hSm


/-- A term the renaming by 768 places leaves alone holds no moved value, so every renaming leaves it. -/
theorem rn_fix_any {x : SymTerm} (h : rn (ρL 768) x = x) (d : Nat) : rn (ρL d) x = x := by
  induction x with
  | const z => rfl
  | unknown => rfl
  | var v =>
    cases v with
    | warpValue s p mm =>
      simp only [rn, ρL, SymTerm.var.injEq, Var.warpValue.injEq] at h ⊢
      by_cases hm : movedW s p
      · simp only [hm, if_true] at h; omega
      · simp [hm]
    | _ => rfl
  | app1 f a ih => simp only [rn, SymTerm.app1.injEq, true_and] at h ⊢; exact ih h
  | app2 f a b iha ihb => simp only [rn, SymTerm.app2.injEq, true_and] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | app3 f a b c iha ihb ihc =>
    simp only [rn, SymTerm.app3.injEq, true_and] at h ⊢; exact ⟨iha h.1, ihb h.2.1, ihc h.2.2⟩

end Sol.TcAnyM
