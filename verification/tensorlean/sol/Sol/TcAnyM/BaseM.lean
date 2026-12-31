import Sol.TcAnyM.Compose
import Sol.TcAnyS.W.Base

/-! # The base of the induction: trip 5 is trip 2 for one multiple, chains included

The 16-tile relation between steps 2400 and 4134 (kernel-checked before), and each of the 96 chain
registers at step 4134 the extension of its chain at step 2400 (kernel-checked here). -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG

/-- Every chain register at step 4134 is its chain at step 2400 extended once. -/
def accBaseB : Bool :=
  (accIdx ++ accIdxM).all fun i => IsAcc ((ck 12).regs.get (.bits .w32) i) &&
    match accExtB (mirB i) 1 ((ck 12).regs.get (.bits .w32) i) with
    | some y => symTermEq y (s4134.regs.get (.bits .w32) i)
    | none => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem accBase_ok : accBaseB = true := by
  decide +kernel

/-- The pack registers hold constants at step 2400. -/
def packBaseB : Bool :=
  (List.range 16).all fun j => match (ck 12).regs.get (.bits .w64) (89 + j) with
    | .const _ => true
    | _ => false

set_option maxRecDepth 100000 in
theorem packBase_ok : packBaseB = true := by
  decide +kernel

theorem tyCode_four {τ : Ty} (h : tyCode τ = 4) : τ = .bits .w64 := by
  cases τ with
  | pred => simp [tyCode] at h
  | bits w => cases w <;> simp [tyCode] at h ⊢

theorem pack_const : ∀ τ i, packKeyB (tyCode τ, i) = true → ∃ z, (ck 12).regs.get τ i = .const z := by
  intro τ i hp
  simp only [packKeyB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  obtain ⟨⟨e1, e2⟩, e3⟩ := hp
  have hτ := tyCode_four e1
  subst hτ
  have := List.all_eq_true.mp packBase_ok (i - 89) (List.mem_range.mpr (by omega))
  rw [show 89 + (i - 89) = i by omega] at this
  split at this
  · rename_i z hz; exact ⟨z, hz⟩
  · cases this

theorem base_relM : CRel (TripRel 1) (ck 12) s4134 := by
  refine cRel_one base_rel (fun i hi => ?_) pack_const
  have := List.all_eq_true.mp accBase_ok i hi
  simp only [Bool.and_eq_true] at this
  obtain ⟨ha, hb⟩ := this
  refine ⟨ha, ?_⟩
  split at hb
  · rename_i y hy
    rw [hy, (symTermEq_iff _ _).mp hb]
  · cases hb

end Sol.TcAnyM
