import Sol.TcAnyM.EpiWT

/-! # The drain's output-write check, in parts of `k` lanes (`WV/` files check each part). -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K Sol.TcAnyM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG

def stvL (T0 lo k : Nat) (c : CSt) : Bool :=
  match c.fr with
  | f :: _ => match f.dec Sol.Tc.Gemm.body with
    | some (.instr gi) => match gi.instr with
      | .stv .global .. => match iexL (stwOf T0) c.regs gi with
        | some r => r.writes.all fun w => (List.range' lo k).all fun t => outOK T0 t w
        | none => false
      | _ => true
    | _ => true
  | [] => true

def walkL (T0 lo k : Nat) : Nat → CSt → Bool
  | 0, _ => true
  | n + 1, c => stvL T0 lo k c && match ctstep Sol.Tc.Gemm.body (iexL (stwOf T0)) (decS T0) c with
    | some (c', _) => walkL T0 lo k n c'
    | none => true

theorem walkL_sound {T0 lo k : Nat} :
    ∀ {n : Nat} {c : CSt}, walkL T0 lo k n c = true → ∀ j < n, ∀ c',
      cstepN Sol.Tc.Gemm.body (iexL (stwOf T0)) (decS T0) j c = some c' → stvL T0 lo k c' = true
  | 0, _, _, j, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, c, h, j, hj, c', hc => by
    simp only [walkL, Bool.and_eq_true] at h
    obtain ⟨h0, h1⟩ := h
    cases j with
    | zero => simp only [cstepN, Option.some.injEq] at hc; subst hc; exact h0
    | succ j =>
      simp only [cstepN] at hc
      split at h1
      · rename_i c2 r hst
        rw [hst] at hc
        exact walkL_sound h1 j (by omega) c' hc
      · rename_i hst
        rw [hst] at hc; cases hc

/-- Four parts of four lanes make one part of 16. -/
theorem stvV_of_L {T0 a : Nat} {c : CSt} (h : ∀ q < 4, stvL T0 (16 * a + 4 * q) 4 c = true) :
    stvVOK T0 a c = true := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  unfold stvVOK; unfold stvL at h0 h1 h2 h3
  split <;> try rfl
  rename_i f _ hfr
  simp only [hfr] at h0 h1 h2 h3
  split <;> try rfl
  rename_i gi hd
  simp only [hd] at h0 h1 h2 h3
  split <;> try rfl
  rename_i hin
  simp only [hin] at h0 h1 h2 h3
  split
  · rename_i r hr
    simp only [hr] at h0 h1 h2 h3
    simp only [List.all_eq_true] at h0 h1 h2 h3 ⊢
    intro w hw t ht
    rw [List.mem_range'_1] at ht
    have : t < 16 * a + 4 * 1 ∨ (16 * a + 4 * 1 ≤ t ∧ t < 16 * a + 4 * 2) ∨ (16 * a + 4 * 2 ≤ t ∧ t < 16 * a + 4 * 3) ∨
        (16 * a + 4 * 3 ≤ t ∧ t < 16 * a + 16) := by omega
    rcases this with hq | hq | hq | hq
    · exact h0 w hw t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · exact h1 w hw t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · exact h2 w hw t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · exact h3 w hw t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · rename_i hr; simp only [hr] at h0; exact h0

end Sol.TcAnyM.ThreadM
