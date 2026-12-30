import Sol.TcAny.RenameStep
import Sol.TcAny.RenamePev
import Sol.TcKS.GemmRunG

/-! # The K = 512 loop renaming

`ρL d`: the renaming of the loop's warp values by `d` places (sites from 399 on, places whose
residue mod 16 is at least 4, the tensor-core result places), the one a trip shift of the trace uses
with `d = 768` for three trips. It is a `LoopRn`, the K = 512 evaluator contexts give its variables and
their images alike, so the decisions and the register rewrite commute with it. -/

namespace Sol.TcAnyS
open Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.Poly

/-- Whether the renaming moves this warp value. -/
def movedW (s p : Nat) : Prop := 399 ≤ s ∧ 4 ≤ p % 16

instance (s p : Nat) : Decidable (movedW s p) := by unfold movedW; infer_instance

/-- The loop renaming by `d` places (`d` a multiple of 16). -/
def ρL (d : Nat) : Var → Var
  | .warpValue s p m => .warpValue s (if movedW s p then p + d else p) m
  | v => v

theorem ρL_loopRn {d : Nat} (hd : d % 16 = 0) : LoopRn (ρL d) where
  inj := by
    intro a b h
    cases a <;> cases b <;> simp only [ρL, Var.warpValue.injEq, reduceCtorEq] at h ⊢ <;> try exact h
    all_goals try (subst h; rfl)
    rename_i s p m s' p' m'
    obtain ⟨rfl, hp, rfl⟩ := h
    refine ⟨rfl, ?_, rfl⟩
    by_cases h1 : movedW s p <;> by_cases h2 : movedW s p' <;> simp only [h1, h2, if_true, if_false] at hp <;>
      unfold movedW at h1 h2 <;> omega
  fix := by
    intro v hv
    cases v <;> try rfl
    exact absurd rfl (hv _ _ _)
  warp := fun s p m => ⟨_, _, _, rfl⟩

open Sol.TcKS.GemmRunG in
theorem vmap0_ρL (d : Nat) (v : Var) : vmap0 (ρL d v) = vmap0 v := by
  cases v <;> try rfl
  rename_i s p m
  simp only [ρL]
  by_cases h : movedW s p
  · have hp : p ≠ 0 := by unfold movedW at h; omega
    simp only [h, if_true]
    unfold vmap0
    split <;> split <;> simp_all
  · simp only [h, if_false]

open Sol.TcKS.GemmRunG in
theorem vmapT_ρL (d t : Nat) (v : Var) : vmapT t (ρL d v) = vmapT t v := by
  cases v <;> try rfl
  all_goals exact vmap0_ρL d _

theorem rn_foldl {α : Type} {ρ : Var → Var} (f : SymTerm → α → SymTerm)
    (hf : ∀ acc x, rn ρ (f acc x) = f (rn ρ acc) x) (l : List α) (a : SymTerm) :
    rn ρ (l.foldl f a) = l.foldl f (rn ρ a) := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp only [List.foldl_cons, ih, hf]

open Sol.TcKS.GemmRunG in
theorem rn_atomT (d i : Nat) : rn (ρL d) (atomT i) = atomT i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl

open Sol.TcKS.GemmRunG in
theorem rn_monoT (d : Nat) (m : Mono) (c : Int) : rn (ρL d) (monoT m c) = monoT m c := by
  unfold monoT
  split
  · rw [rn_foldl _ (fun acc x => by simp [rn_atomT]), rn_atomT]
  · rw [rn_foldl _ (fun acc x => by simp [rn_atomT])]; rfl

open Sol.TcKS.GemmRunG in
theorem rn_toTerm (d : Nat) (p : Poly) : rn (ρL d) (toTerm p) = toTerm p := by
  unfold toTerm
  have hs : ∀ (acc : SymTerm) (mc : Mono × Int),
      rn (ρL d) (if 0 ≤ mc.2 then SymTerm.app2 (.ibin .add u64) acc (monoT mc.1 mc.2)
        else .app2 (.ibin .sub u64) acc (monoT mc.1 (-mc.2))) =
      (if 0 ≤ mc.2 then SymTerm.app2 (.ibin .add u64) (rn (ρL d) acc) (monoT mc.1 mc.2)
        else .app2 (.ibin .sub u64) (rn (ρL d) acc) (monoT mc.1 (-mc.2))) := by
    intro acc mc; split_ifs <;> simp [rn_monoT]
  split
  · rfl
  · split
    · rename_i m c rest
      split_ifs
      · rw [rn_foldl _ hs, rn_monoT]
      · rw [rn_foldl _ hs]; rfl
    · rfl

open Sol.TcKS.GemmRunG in
theorem uniP_rn (d : Nat) (x : SymTerm) : uniP (rn (ρL d) x) = rn (ρL d) (uniP x) := by
  have h0 := pev_rn (ρ := ρL d) (C := C0) (vmap0_ρL d) x
  have hT : ∀ t, pev (CT t) (rn (ρL d) x) = pev (CT t) x := fun t => pev_rn (vmapT_ρL d t) x
  have hrb : ∀ p, rebuild (rn (ρL d) x) p = rn (ρL d) (rebuild x p) := by
    intro p
    unfold rebuild
    split
    · rfl
    · dsimp only; split_ifs <;> simp [rn_toTerm]
  have hall : ∀ p, (TcKS.GemmRun.lanes.all fun i => pev (CT i) (rn (ρL d) x) == some p) =
      (TcKS.GemmRun.lanes.all fun i => pev (CT i) x == some p) := by
    intro p; simp only [hT]
  cases hx : x with
  | const z => rfl
  | _ =>
    rw [← hx]
    have hnc : ∀ z, rn (ρL d) x ≠ .const z := by intro z h; rw [rn_eq_const] at h; rw [hx] at h; cases h
    unfold uniP
    split
    · rename_i z hz; exact absurd hz (hnc z)
    · rw [hx]
      dsimp only
      rw [← hx, h0, hT 0]
      split
      · exact hrb _
      · split
        · rw [hall]; split_ifs
          · exact hrb _
          · rfl
        · rfl

open Sol.TcKS.GemmRunG in
theorem decOfG_rn (d t : Nat) (g : SymTerm) : decOfG t (rn (ρL d) g) = decOfG t g := by
  unfold decOfG; rw [pev_rn (vmapT_ρL d t)]

open Sol.TcKS.GemmRunG in
theorem decAllG_rn (d : Nat) (g : SymTerm) : decAllG (rn (ρL d) g) = decAllG g := by
  simp only [decAllG, decOfG_rn]

open Sol.TcKS.GemmRunG in
/-- The register rewrite leaves a term alone where neither the uniform nor the lane-0 evaluation
gives a polynomial. -/
theorem uniP_of_pev_none {x : SymTerm} (h0 : pev C0 x = none) (h1 : pev (CT 0) x = none) : uniP x = x := by
  unfold uniP
  split
  · rfl
  · rw [h0]; simp only [h1]

theorem pev_app2_none_right {C : Ctx} {f : Fn2} {a b : SymTerm} (h : pev C b = none) :
    pev C (.app2 f a b) = none := by
  simp only [pev, h, Option.bind_eq_bind, Option.bind_none]
  cases pev C a <;> rfl


open Sol.TcKS.GemmRunG in
theorem decOfK_rn (d T t : Nat) (g : SymTerm) : decOfK T t (rn (ρL d) g) = decOfK T t g := by
  unfold decOfK
  rw [pev_rn (C := CtK T t) (fun v => by simp only [CtK]; rw [vmapT_ρL d t v])]

open Sol.TcKS.GemmRunG in
theorem decK_rn (d T : Nat) (g : SymTerm) : decK T (rn (ρL d) g) = decK T g := by
  simp only [decK, decOfK_rn]


open Sol.TcKS.GemmRunG in
theorem decS_rn (d T : Nat) (g : SymTerm) : decS T (rn (ρL d) g) = decS T g := by
  simp only [decS, decAllG_rn, decK_rn]

end Sol.TcAnyS
