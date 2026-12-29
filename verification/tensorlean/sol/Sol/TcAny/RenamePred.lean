import Sol.TcAny.RenameRegs

/-! # Renaming and the stepper's term checks

The checks the instruction stepper makes on terms (integer-only, total integer or predicate, the shape
tests, run dependence) give the same answer on a renamed term, when the renaming keeps each variable's
class. -/

namespace Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StepVal

variable {ρ : Var → Var}

theorem isIntOnly_rn {d : Var → Bool} (hd : ∀ v, d (ρ v) = d v) (x : SymTerm) :
    isIntOnly d (rn ρ x) = isIntOnly d x := by
  induction x <;> simp_all [isIntOnly]

theorem divSafe_rn (f : Fn2) (b : SymTerm) : divSafe f (rn ρ b) = divSafe f b := by
  unfold divSafe
  cases f <;> try rfl
  cases b with
  | app2 g x y =>
    cases g <;> try rfl
    rename_i op t
    cases op <;> try rfl
    cases x with
    | app2 g2 x2 y2 =>
      cases g2 <;> try (cases y <;> rfl)
      rename_i op2 _
      cases op2 <;> try (cases y <;> rfl)
      cases y2 <;> cases y <;> rfl
    | _ => cases y <;> rfl
  | _ => rfl

theorem isTotalInt_rn {d : Var → Bool} (hd : ∀ v, d (ρ v) = d v) (x : SymTerm) :
    isTotalInt d (rn ρ x) = isTotalInt d x := by
  induction x with
  | app2 f a b iha ihb =>
    simp only [rn_app2, isTotalInt, iha, ihb]
    rw [divSafe_rn]
  | _ => simp_all [isTotalInt]

theorem isTotalPred_rn {d : Var → Bool} (hd : ∀ v, d (ρ v) = d v) (x : SymTerm) :
    isTotalPred d (rn ρ x) = isTotalPred d x := by
  induction x with
  | const z => rfl
  | unknown => rfl
  | var v => rfl
  | app1 f a ih => cases f <;> simp_all [isTotalPred]
  | app2 f a b iha ihb => cases f <;> simp_all [isTotalPred, isTotalInt_rn hd]
  | app3 f a b c iha ihb ihc => cases f <;> simp_all [isTotalPred, isTotalInt_rn hd]

theorem isSelpHead_rn (x : SymTerm) : isSelpHead (rn ρ x) = isSelpHead x := by
  cases x <;> try rfl
  rename_i f _ _ _; cases f <;> rfl

theorem isDataNonIntTerm_rn (x : SymTerm) : isDataNonIntTerm (rn ρ x) = isDataNonIntTerm x := by
  cases x with
  | app1 f a => cases f <;> try rfl
                rename_i dt _ _ _; cases dt <;> rfl
  | app2 f a b => cases f <;> rfl
  | app3 f a b c => cases f <;> rfl
  | _ => rfl

theorem isScalar32ValTerm_rn (x : SymTerm) : isScalar32ValTerm (rn ρ x) = isScalar32ValTerm x := by
  induction x with
  | app1 f a ih => simp only [rn_app1]; unfold isScalar32ValTerm; split <;> split <;> simp_all <;> (apply_assumption <;> rfl)
  | app2 f a b iha ihb => simp only [rn_app2]; unfold isScalar32ValTerm; split <;> split <;> simp_all <;> (apply_assumption <;> rfl)
  | app3 f a b c iha ihb ihc => simp only [rn_app3]; unfold isScalar32ValTerm; split <;> split <;> simp_all <;> (apply_assumption <;> rfl)
  | _ => rfl

theorem intValued_rn (x : SymTerm) : (rn ρ x).intValued = x.intValued := by
  induction x with
  | app3 f a b c iha ihb ihc => cases f <;> simp_all [SymTerm.intValued]
  | _ => rfl

theorem hasUnknown_rn (x : SymTerm) : (rn ρ x).hasUnknown = x.hasUnknown := by
  induction x <;> simp_all [SymTerm.hasUnknown]

theorem mentions_rn {p : Var → Bool} (hp : ∀ v, p (ρ v) = p v) (x : SymTerm) :
    (rn ρ x).mentions p = x.mentions p := by
  induction x <;> simp_all [SymTerm.mentions]

theorem dependsOnRun_rn (hd : ∀ v, (ρ v).isData = v.isData) (x : SymTerm) :
    (rn ρ x).dependsOnRun = x.dependsOnRun := by
  induction x with
  | app2 f a b iha ihb =>
    cases f <;> simp_all [SymTerm.dependsOnRun, hasUnknown_rn, mentions_rn hd]
  | _ => simp_all [SymTerm.dependsOnRun]

theorem mkSelpPure_rn (hρ : Function.Injective ρ) (c t f : SymTerm) :
    rn ρ (mkSelpPure c t f) = mkSelpPure (rn ρ c) (rn ρ t) (rn ρ f) := by
  unfold mkSelpPure
  cases c with
  | const z =>
    simp only [rn_const]
    split <;> (try rfl)
    simp only [symTermEq_eq_beq, beq_rn hρ]
    split_ifs <;> rfl
  | _ => simp only [rn_unknown, rn_var, rn_app1, rn_app2, rn_app3, symTermEq_eq_beq, beq_rn hρ]; split_ifs <;> rfl

theorem mkAndPure_rn (a b : SymTerm) : rn ρ (mkAndPure a b) = mkAndPure (rn ρ a) (rn ρ b) := by
  unfold mkAndPure
  split <;> split <;> simp_all [rn_eq_const]

end Sol.TcAny
