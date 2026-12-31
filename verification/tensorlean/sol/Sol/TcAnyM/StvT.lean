import Sol.TcAnyM.InstrT
import Sol.TcAnyM.WritesM
import Sol.TcAnyM.DrainAll

/-! # The output stores' ranges for `T` tiles

The four global stores are at the end of the drain. Their address terms are the `T0` drain's (the
trip relation fixes them), and those read as polynomials in every lane, below `2^60` for every launch
within `Bd` (`walkSV` from the drain's last checkpoint). So each store range stays below `2^64`. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG
open Sol.Tc.Poly (pev ival)

/-- A global vector store's address reads as a polynomial below `2^60` in every lane. -/
def stvAddrOK (c : CSt) : Bool :=
  match c.fr with
  | f :: _ => match f.dec Sol.Tc.Gemm.body with
    | some (.instr gi) => match gi.instr with
      | .stv .global t _ x vs => decide (vs.length * t.width.bytes ≤ 64) &&
          (List.range 128).all fun i => match pev (CT i) (c.regs.addr x) with
            | some p => decide (0 ≤ (ival Bd p).1) && decide ((ival Bd p).2 + 64 < 2 ^ 60)
            | none => false
      | _ => true
    | _ => true
  | [] => true

/-- `n` steps with the store check at each. -/
def walkSV (s : List (Nat × SymTerm × SymTerm)) (T0 : Nat) : Nat → CSt → Bool
  | 0, _ => true
  | n + 1, a => stvAddrOK a && match ctstep Sol.Tc.Gemm.body (iexL s) (decS T0) a with
    | some (a', _) => walkSV s T0 n a'
    | none => true

theorem walkSV_sound {s : List (Nat × SymTerm × SymTerm)} {T0 : Nat} :
    ∀ {n : Nat} {a : CSt}, walkSV s T0 n a = true → ∀ j < n, ∀ c,
      cstepN Sol.Tc.Gemm.body (iexL s) (decS T0) j a = some c → stvAddrOK c = true
  | 0, _, _, j, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, a, h, j, hj, c, hc => by
    simp only [walkSV, Bool.and_eq_true] at h
    obtain ⟨h0, h1⟩ := h
    cases j with
    | zero => simp only [cstepN, Option.some.injEq] at hc; subst hc; exact h0
    | succ j =>
      simp only [cstepN] at hc
      split at h1
      · rename_i a' r hst
        rw [hst] at hc
        exact walkSV_sound h1 j (by omega) c hc
      · rename_i hst
        rw [hst] at hc; cases hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sv9 : walkSV stw9 9 132 (ckD9.getD 19 s4134) = true := by decide +kernel

end Sol.TcAnyM
