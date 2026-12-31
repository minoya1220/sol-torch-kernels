import PtxSem.Symbolic.SymTerm

/-! # Renaming the variables of a term

The first layer of the trip lemma for the GEMM at any `K`: a term with each variable renamed by an
injective map, and the term constructors (`mk1`, `mk2`, `mk3`) commuting with it. -/

namespace Sol.TcAny
open PtxSem.Symbolic PtxSem.Symbolic.SymTerm

/-- `x` with each variable `v` renamed to `ρ v`. -/
def rn (ρ : Var → Var) : SymTerm → SymTerm
  | .var v => .var (ρ v)
  | .app1 f a => .app1 f (rn ρ a)
  | .app2 f a b => .app2 f (rn ρ a) (rn ρ b)
  | .app3 f a b c => .app3 f (rn ρ a) (rn ρ b) (rn ρ c)
  | .const z => .const z
  | .unknown => .unknown

section
variable {ρ : Var → Var}

@[simp] theorem rn_const (z : ℤ) : rn ρ (.const z) = .const z := rfl
@[simp] theorem rn_unknown : rn ρ .unknown = .unknown := rfl
@[simp] theorem rn_var (v : Var) : rn ρ (.var v) = .var (ρ v) := rfl
@[simp] theorem rn_app1 (f : Fn1) (a : SymTerm) : rn ρ (.app1 f a) = .app1 f (rn ρ a) := rfl
@[simp] theorem rn_app2 (f : Fn2) (a b : SymTerm) : rn ρ (.app2 f a b) = .app2 f (rn ρ a) (rn ρ b) := rfl
@[simp] theorem rn_app3 (f : Fn3) (a b c : SymTerm) : rn ρ (.app3 f a b c) = .app3 f (rn ρ a) (rn ρ b) (rn ρ c) := rfl

theorem rn_inj (hρ : Function.Injective ρ) : Function.Injective (rn ρ) := by
  intro x
  induction x with
  | const z => intro y h; cases y <;> simp_all
  | var v => intro y h; cases y <;> simp_all [hρ.eq_iff]
  | app1 f a ih =>
    intro y h; cases y <;> simp only [rn_app1, rn_app2, rn_app3, rn_var, rn_const, rn_unknown, SymTerm.app1.injEq,
      reduceCtorEq] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | app2 f a b iha ihb =>
    intro y h; cases y <;> simp only [rn_app1, rn_app2, rn_app3, rn_var, rn_const, rn_unknown, SymTerm.app2.injEq,
      reduceCtorEq] at h ⊢
    exact ⟨h.1, iha h.2.1, ihb h.2.2⟩
  | app3 f a b c iha ihb ihc =>
    intro y h; cases y <;> simp only [rn_app1, rn_app2, rn_app3, rn_var, rn_const, rn_unknown, SymTerm.app3.injEq,
      reduceCtorEq] at h ⊢
    exact ⟨h.1, iha h.2.1, ihb h.2.2.1, ihc h.2.2.2⟩
  | unknown => intro y h; cases y <;> simp_all

theorem rn_eq_const {x : SymTerm} {z : ℤ} : rn ρ x = .const z ↔ x = .const z := by
  cases x <;> simp

theorem rn_eq_unknown {x : SymTerm} : rn ρ x = .unknown ↔ x = .unknown := by
  cases x <;> simp


theorem rn_eq_var {x : SymTerm} {w : Var} : rn ρ x = .var w ↔ ∃ v, x = .var v ∧ ρ v = w := by
  cases x <;> simp

theorem rn_eq_app1 {x : SymTerm} {f : Fn1} {y : SymTerm} :
    rn ρ x = .app1 f y ↔ ∃ x', x = .app1 f x' ∧ rn ρ x' = y := by
  cases x <;> simp [and_comm, eq_comm]

theorem rn_eq_app2 {x : SymTerm} {f : Fn2} {y z : SymTerm} :
    rn ρ x = .app2 f y z ↔ ∃ x₁ x₂, x = .app2 f x₁ x₂ ∧ rn ρ x₁ = y ∧ rn ρ x₂ = z := by
  cases x <;> simp [eq_comm]

theorem rn_eq_app3 {x : SymTerm} {f : Fn3} {y z w : SymTerm} :
    rn ρ x = .app3 f y z w ↔ ∃ x₁ x₂ x₃, x = .app3 f x₁ x₂ x₃ ∧ rn ρ x₁ = y ∧ rn ρ x₂ = z ∧ rn ρ x₃ = w := by
  cases x <;> simp [eq_comm]

theorem intWidth_rn (x : SymTerm) : (rn ρ x).intWidth? = x.intWidth? := by
  cases x with
  | app1 f a => cases f <;> rfl
  | app2 f a b => cases f <;> rfl
  | _ => rfl

theorem nonnegValue_rn (x : SymTerm) : (rn ρ x).nonnegValue = x.nonnegValue := by
  cases x with
  | app2 f a b => cases f <;> rfl
  | _ => rfl

@[simp] theorem intWidth_var (v : Var) : (SymTerm.var v).intWidth? = none := rfl
@[simp] theorem intWidth_const (z : ℤ) : (SymTerm.const z).intWidth? = none := rfl
@[simp] theorem intWidth_unknown : SymTerm.unknown.intWidth? = none := rfl
@[simp] theorem intWidth_app3 (f : Fn3) (a b c : SymTerm) : (SymTerm.app3 f a b c).intWidth? = none := rfl
theorem intWidth_app1_rn (f : Fn1) (a : SymTerm) : (SymTerm.app1 f (rn ρ a)).intWidth? = (SymTerm.app1 f a).intWidth? := by
  cases f <;> rfl
theorem intWidth_app2_rn (f : Fn2) (a b : SymTerm) :
    (SymTerm.app2 f (rn ρ a) (rn ρ b)).intWidth? = (SymTerm.app2 f a b).intWidth? := by
  cases f <;> rfl
theorem nonnegValue_app2_rn (f : Fn2) (a b : SymTerm) :
    (SymTerm.app2 f (rn ρ a) (rn ρ b)).nonnegValue = (SymTerm.app2 f a b).nonnegValue := by
  cases f <;> rfl

set_option maxHeartbeats 0 in
set_option linter.unusedSimpArgs false in
/-- The two-argument constructor commutes with an injective renaming. -/
theorem rn_mk2 (hρ : Function.Injective ρ) (f : Fn2) (a b : SymTerm) :
    rn ρ (mk2 f a b) = mk2 f (rn ρ a) (rn ρ b) := by
  have hi := rn_inj hρ
  unfold mk2
  split
  all_goals (try simp only [rn_const, rn_app1, rn_app2, rn_app3, rn_unknown, rn_var])
  all_goals (try rfl)
  all_goals (try (rcases a with _ | _ | _ | _ | _ | _)) <;> (try (rcases b with _ | _ | _ | _ | _ | _)) <;>
    (try simp only [rn_const, rn_app1, rn_app2, rn_app3, rn_unknown, rn_var] at *) <;> (try rfl) <;> (try simp_all)
  all_goals (try simp only [beq_iff_eq, hi.eq_iff, intWidth_rn, nonnegValue_rn, rn_eq_unknown, Bool.and_eq_true,
    decide_eq_true_eq, intWidth_app1_rn, intWidth_app2_rn, apply_ite (rn ρ)])
  all_goals (try split_ifs)
  all_goals (try (repeat' split)) <;> (try simp_all [hi.eq_iff, intWidth_rn, nonnegValue_rn, rn_eq_unknown, rn_eq_const, rn_eq_var, rn_eq_app1, rn_eq_app2, rn_eq_app3, intWidth_app1_rn, intWidth_app2_rn, nonnegValue_app2_rn])
  all_goals (try (exfalso; rename_i h₁ h₂; rcases h₂ with ⟨⟨⟨-, -⟩, rfl⟩, hw⟩; exact h₁ hw))
  all_goals (try (exfalso; rename_i h₁; rcases h₁ with ⟨⟨⟨-, -⟩, rfl⟩, hw⟩; rename_i h₂; exact h₂ hw))
  all_goals (try (exfalso; rename_i hall _ _ _ _; exact hall _ _ _ _ rfl rfl rfl rfl))
  all_goals (try (exfalso; rename_i hall _ _ _; exact hall _ _ _ _ rfl rfl rfl rfl))
  all_goals (exfalso; aesop (add norm simp [rn_eq_unknown, intWidth_rn, nonnegValue_rn]) (add unsafe tactic (by linarith)))


theorem isWord64_rn (x : SymTerm) : (rn ρ x).isWord64 = x.isWord64 := by
  cases x with
  | app1 f a => cases f <;> rfl
  | app2 f a b => cases f <;> rfl
  | _ => rfl

theorem rn_eq_app1_rn (hρ : Function.Injective ρ) {x y : SymTerm} {f : Fn1} :
    rn ρ x = .app1 f (rn ρ y) ↔ x = .app1 f y := by
  rw [← rn_app1]; exact (rn_inj hρ).eq_iff

set_option maxHeartbeats 0 in
theorem fastDivOf_rn (hρ : Function.Injective ρ) (c x y : SymTerm) :
    fastDivOf? (rn ρ c) (rn ρ x) (rn ρ y) = (fastDivOf? c x y).map (rn ρ) := by
  have hi := rn_inj hρ
  unfold fastDivOf?
  symm
  split
  all_goals (try simp only [rn_const, rn_app1, rn_app2, rn_app3, rn_unknown, rn_var, Option.map])
  all_goals (try (split_ifs <;> simp_all [hi.eq_iff, isWord64_rn, rn_eq_app1_rn hρ]))
  all_goals (split <;> [skip; rfl])
  all_goals
    exfalso
    simp only [rn_eq_const, rn_eq_app1, rn_eq_app2, rn_eq_app3] at *
    aesop (config := { terminal := false })
    apply_assumption <;> rfl

set_option maxHeartbeats 0 in
theorem fastRemOf_rn (hρ : Function.Injective ρ) (c x y : SymTerm) :
    fastRemOf? (rn ρ c) (rn ρ x) (rn ρ y) = (fastRemOf? c x y).map (rn ρ) := by
  have hi := rn_inj hρ
  unfold fastRemOf?
  dsimp only
  symm
  split
  all_goals (try simp only [rn_const, rn_app1, rn_app2, rn_app3, rn_unknown, rn_var, Option.map])
  all_goals (try (split_ifs <;> simp_all [hi.eq_iff, isWord64_rn, rn_eq_app1_rn hρ]))
  all_goals (split <;> [skip; rfl])
  all_goals
    exfalso
    simp only [rn_eq_const, rn_eq_app1, rn_eq_app2, rn_eq_app3] at *
    aesop (config := { terminal := false })
    apply_assumption <;> rfl

theorem orElse_map (f : SymTerm → SymTerm) (o p : Option SymTerm) : (o.map f <|> p.map f) = (o <|> p).map f := by
  cases o <;> cases p <;> rfl

theorem selp_tail (hρ : Function.Injective ρ) (o : Option SymTerm) (a b c : SymTerm) :
    (match o.map (rn ρ) with
      | some d => d
      | none => if rn ρ b = rn ρ c then rn ρ b else .app3 .selp (rn ρ a) (rn ρ b) (rn ρ c)) =
    rn ρ (match o with
      | some d => d
      | none => if b = c then b else .app3 .selp a b c) := by
  cases o with
  | none => simp only [Option.map, (rn_inj hρ).eq_iff]; split_ifs <;> rfl
  | some d => rfl

set_option maxHeartbeats 0 in
set_option linter.unusedSimpArgs false in
theorem rn_mk3 (hρ : Function.Injective ρ) (f : Fn3) (a b c : SymTerm) :
    rn ρ (mk3 f a b c) = mk3 f (rn ρ a) (rn ρ b) (rn ρ c) := by
  have hi := rn_inj hρ
  unfold mk3
  split
  next x b c =>
    simp only [rn_const]
    split_ifs <;> rfl
  next _ _ _ _ ha =>
    have ha' : ∀ x, rn ρ a ≠ .const x := fun x h => ha x ((rn_eq_const (ρ := ρ)).mp h)
    symm
    split
    all_goals (try (exfalso; simp_all [rn_eq_const]; done))
    all_goals (try (rw [fastDivOf_rn hρ, fastRemOf_rn hρ, orElse_map]; exact selp_tail hρ _ a b c))
  all_goals
    try simp only [rn_const, rn_app1, rn_app2, rn_app3, rn_unknown, rn_var]
    symm
    split
    all_goals (try (exfalso; simp_all [rn_eq_const, rn_eq_unknown]; done))
  all_goals (try simp only [rn_eq_unknown, hi.eq_iff, apply_ite (rn ρ), rn_mk2 hρ])
  all_goals (try (split <;> simp))
  all_goals (try split_ifs)
  all_goals (try rfl)
  all_goals simp_all


theorem beq_rn (hρ : Function.Injective ρ) (x y : SymTerm) : (rn ρ x == rn ρ y) = (x == y) :=
  Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, (rn_inj hρ).eq_iff])

theorem beq_rn_const (x : SymTerm) (z : ℤ) : (rn ρ x == .const z) = (x == .const z) :=
  Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, rn_eq_const])

theorem beq_rn_unknown (x : SymTerm) : (rn ρ x == .unknown) = (x == .unknown) :=
  Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, rn_eq_unknown])

theorem neededBy_rn (hρ : Function.Injective ρ) (y x : SymTerm) : (rn ρ y).neededBy (rn ρ x) = y.neededBy x := by
  have hi := rn_inj hρ
  induction x with
  | app1 f a ih => simp only [rn_app1, neededBy, ih]; rw [← rn_app1 (ρ := ρ) f a, beq_rn hρ]
  | app2 f a b iha ihb => simp only [rn_app2, neededBy, iha, ihb]; rw [← rn_app2 (ρ := ρ) f a b, beq_rn hρ]
  | app3 f a b c iha ihb ihc =>
    cases f with
    | selp => simp only [rn_app3, neededBy, iha]; rw [← rn_app3 (ρ := ρ) _ a b c, beq_rn hρ]
    | _ => simp only [rn_app3, neededBy, iha, ihb, ihc]; rw [← rn_app3 (ρ := ρ) _ a b c, beq_rn hρ]
  | var v => simp only [rn_var, neededBy]; rw [← rn_var (ρ := ρ) v, beq_rn hρ]
  | const z => simp only [rn_const, neededBy, beq_rn_const]
  | unknown => simp only [rn_unknown, neededBy, beq_rn_unknown]

theorem valuedWhere_rn (hρ : Function.Injective ρ) (x y : SymTerm) :
    (rn ρ x).valuedWhere (rn ρ y) = x.valuedWhere y := by
  induction y with
  | app1 f a ih => simp only [rn_app1, valuedWhere, ih]; rw [← rn_app1 (ρ := ρ) f a, neededBy_rn hρ]
  | app2 f a b iha ihb => simp only [rn_app2, valuedWhere, iha, ihb]; rw [← rn_app2 (ρ := ρ) f a b, neededBy_rn hρ]
  | app3 f a b c iha ihb ihc =>
    simp only [rn_app3, valuedWhere, iha, ihb, ihc]; rw [← rn_app3 (ρ := ρ) f a b c, neededBy_rn hρ]
  | var v => simp only [rn_var, valuedWhere]; rw [← rn_var (ρ := ρ) v, neededBy_rn hρ]
  | const z => simp only [rn_const, valuedWhere]
  | unknown => simp only [rn_unknown, valuedWhere]; exact neededBy_rn hρ .unknown x

theorem dataRoot_rn (x : SymTerm) : (rn ρ x).dataRoot = x.dataRoot := by
  induction x with
  | app1 f a _ => cases f <;> rfl
  | app2 f a b _ _ => rfl
  | app3 f a b c _ ihb ihc => cases f <;> simp only [rn_app3, dataRoot, ihb, ihc]
  | _ => rfl

theorem halfOfPack_rn (hρ : Function.Injective ρ) (f : Fn1) (q : PtxSem.Semantics.PackTy) (x y : SymTerm) :
    rn ρ (halfOfPack f q x y) = halfOfPack f q (rn ρ x) (rn ρ y) := by
  unfold halfOfPack
  cases f <;> simp only [dataRoot_rn, valuedWhere_rn hρ] <;> (try split_ifs) <;> rfl

theorem zextOf_rn (x : SymTerm) : (rn ρ x).zextOf? = x.zextOf?.map (rn ρ) := by
  cases x with
  | app1 f a =>
    simp only [rn_app1, zextOf?]
    split
    · rename_i heq; obtain ⟨rfl, rfl⟩ := heq; rfl
    · rename_i hne
      split
      · rename_i rnd ftz approx full _ heq
        obtain ⟨rfl, rfl⟩ := heq
        exfalso
        cases ftz <;> cases approx <;> cases full <;> simp_all
      · rfl
  | _ => rfl

theorem shiftedOf_rn (x : SymTerm) : (rn ρ x).shiftedOf? = x.shiftedOf?.map (rn ρ) := by
  cases x with
  | app2 f a b =>
    simp only [rn_app2, shiftedOf?]
    split
    · rename_i heq
      injection heq with hf ha hb
      subst hf
      have hb' : b = .const 32 := rn_eq_const.mp hb
      subst hb'
      rw [← ha]
      exact zextOf_rn a
    · rename_i hne
      split
      · rename_i heq
        injection heq with hf ha hb
        subst hf ha hb
        exact (hne _ _ rfl).elim
      · rfl
  | _ => rfl

theorem pairOfOr_rn (x y : SymTerm) :
    pairOfOr (rn ρ x) (rn ρ y) = (pairOfOr x y).map fun p => (rn ρ p.1, rn ρ p.2) := by
  unfold pairOfOr
  rw [zextOf_rn, shiftedOf_rn, shiftedOf_rn, zextOf_rn]
  cases x.zextOf? <;> cases y.shiftedOf? <;> cases x.shiftedOf? <;> cases y.zextOf? <;> rfl

theorem halfOfOr_rn (f : Fn1) (t : PtxSem.Semantics.ITy) (x y : SymTerm) :
    rn ρ (halfOfOr f t x y) = halfOfOr f t (rn ρ x) (rn ρ y) := by
  unfold halfOfOr
  rw [pairOfOr_rn]
  rcases pairOfOr x y with _ | ⟨a, b⟩
  · cases f with
    | lo p => cases p <;> rfl
    | hi p => cases p <;> rfl
    | _ => rfl
  · cases f with
    | lo p => cases p <;> simp only [Option.map, dataRoot_rn] <;> (try split_ifs) <;> rfl
    | hi p => cases p <;> simp only [Option.map, dataRoot_rn] <;> (try split_ifs) <;> rfl
    | _ => rfl

set_option maxHeartbeats 0 in
theorem rn_mk1 (hρ : Function.Injective ρ) (f : Fn1) (x : SymTerm) : rn ρ (mk1 f x) = mk1 f (rn ρ x) := by
  induction x with
  | const z =>
    simp only [rn_const, mk1]
    split <;> (try split_ifs) <;> rfl
  | unknown => rfl
  | var v => rfl
  | app1 g a ih =>
    cases g with
    | fun1 op s t =>
      simp only [rn_app1, mk1]
      split_ifs
      · rw [← ih]
        generalize mk1 f a = m
        cases m <;> rfl
      · rfl
    | _ => simp only [rn_app1, mk1, dataRoot_rn] <;> (try split_ifs) <;> rfl
  | app2 g a b iha ihb =>
    cases g with
    | pack q => simp only [rn_app2, mk1]; exact halfOfPack_rn hρ f q a b
    | ibin op t =>
      cases op <;> simp only [rn_app2, mk1] <;> (try exact halfOfOr_rn f t a b) <;> rfl
    | fbin op s t =>
      simp only [rn_app2, mk1]
      split_ifs
      · rw [rn_mk2 hρ, iha, ihb]
      · rfl
    | _ => rfl
  | app3 g a b c iha ihb ihc =>
    cases g with
    | ffma s t =>
      simp only [rn_app3, mk1]
      split_ifs
      · rw [rn_mk3 hρ, iha, ihb, ihc]
      · rfl
    | _ => rfl

end
end Sol.TcAny
