import Sol.TcAny.RenamePred

/-! # One ordinary instruction under renaming

A renaming of the loop's warp values (`LoopRn`): injective, fixing every other variable, sending warp
values to warp values. The instruction stepper commutes with it: run on the renamed registers, it
gives the renamed result. -/

namespace Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.StmtCert

/-- A renaming of warp values only. -/
structure LoopRn (ρ : Var → Var) : Prop where
  inj : Function.Injective ρ
  fix : ∀ v, (∀ s p m, v ≠ .warpValue s p m) → ρ v = v
  warp : ∀ s p m, ∃ s' p' m', ρ (.warpValue s p m) = .warpValue s' p' m'

variable {ρ : Var → Var}

theorem LoopRn.cls (hL : LoopRn ρ) {d : Var → Bool}
    (hw : ∀ s p m s' p' m', d (.warpValue s p m) = d (.warpValue s' p' m')) : ∀ v, d (ρ v) = d v := by
  intro v
  by_cases h : ∃ s p m, v = .warpValue s p m
  · obtain ⟨s, p, m, rfl⟩ := h
    obtain ⟨s', p', m', h'⟩ := hL.warp s p m
    rw [h', hw]
  · push_neg at h
    rw [hL.fix v h]

theorem LoopRn.initReg (hL : LoopRn ρ) (c i : Nat) : ρ (.initReg c i) = .initReg c i :=
  hL.fix _ (by intro s p m h; cases h)

theorem LoopRn.rn_fix (hL : LoopRn ρ) {x : SymTerm} (h : x.mentions (fun | .warpValue .. => true | _ => false) = false) :
    rn ρ x = x := by
  induction x with
  | var v =>
    simp only [rn_var, SymTerm.var.injEq]
    apply hL.fix
    intro s p m hv; subst hv; simp [SymTerm.mentions] at h
  | const => rfl
  | unknown => rfl
  | app1 f a ih => simp_all [SymTerm.mentions]
  | app2 f a b iha ihb => simp_all [SymTerm.mentions]
  | app3 f a b c iha ihb ihc => simp_all [SymTerm.mentions]

/-- A read with its terms renamed. -/
def rnRd (ρ : Var → Var) (r : SymGlobalRead) : SymGlobalRead := ⟨rn ρ r.guard, rn ρ r.addr, r.width⟩

theorem LoopRn.tid (hL : LoopRn ρ) : ρ .tid = .tid := hL.fix _ (by intro s p m h; cases h)
theorem LoopRn.sreg (hL : LoopRn ρ) (r : SReg) : ρ (.sreg r) = .sreg r := hL.fix _ (by intro s p m h; cases h)
theorem LoopRn.param (hL : LoopRn ρ) (o : Nat) (w : Width) : ρ (.param o w) = .param o w :=
  hL.fix _ (by intro s p m h; cases h)

theorem sregTerm_rn (hL : LoopRn ρ) (block : Dim3) (s : SReg) :
    rn ρ (sregTermBlockPure block s) = sregTermBlockPure block s := by
  cases s <;> simp only [sregTermBlockPure, pureMk2_eq] <;> (try split_ifs) <;>
    simp [rn_mk2 hL.inj, hL.tid, hL.sreg]

theorem pureParamValue_rn (hL : LoopRn ρ) (t : ITy) (w : Width) (a : SymTerm) (i : Nat) :
    rn ρ (pureParamValue t w a i) = pureParamValue t w a i := by
  unfold pureParamValue
  split
  · simp only [pureMk1_eq]; split_ifs <;> simp [rn_mk1 hL.inj, hL.param]
  · rfl

theorem pureMk3_rn (hL : LoopRn ρ) (f : Fn3) (a b c : SymTerm) :
    rn ρ (pureMk3 f a b c) = pureMk3 f (rn ρ a) (rn ρ b) (rn ρ c) := by
  by_cases hf : f = .selp
  · subst hf
    cases a <;> cases b <;> cases c <;> simp [pureMk3, isUnknownTerm] <;> (try split) <;> rfl
  · rw [pureMk3_eq hf, pureMk3_eq hf, rn_mk3 hL.inj]

theorem set_sreg_rn (hL : LoopRn ρ) (pr : PureRegs) (τ : Ty) (i : Nat) (block : Dim3) (s : SReg) :
    (rnR ρ pr).set τ i (sregTermBlockPure block s) = rnR ρ (pr.set τ i (sregTermBlockPure block s)) := by
  rw [set_rn, sregTerm_rn hL]

theorem foldl_set_rn {α : Type} (τ : Ty) (idx : α → Nat) (F : α → SymTerm) (l : List α) (pr : PureRegs) :
    rnR ρ (l.foldl (fun acc x => acc.set τ (idx x) (F x)) pr) =
      l.foldl (fun acc x => acc.set τ (idx x) (rn ρ (F x))) (rnR ρ pr) := by
  induction l generalizing pr with
  | nil => rfl
  | cons x l ih => simp only [List.foldl_cons, ih, set_rn]

theorem globalInitCellTerm_rn (hL : LoopRn ρ) (t : ITy) (w : Width) (a : SymTerm) :
    rn ρ (globalInitCellTerm t w a) = globalInitCellTerm t w (rn ρ a) := by
  unfold globalInitCellTerm
  split_ifs <;> simp [rn_mk1 hL.inj]

theorem vecCellTermPure_rn (hL : LoopRn ρ) (b : SymTerm) (t : ITy) (j : Nat) :
    rn ρ (vecCellTermPure b t j) = vecCellTermPure (rn ρ b) t j := by
  unfold vecCellTermPure
  split_ifs <;> simp [pureMk2_eq, rn_mk2 hL.inj]

theorem pureStepInstr_rn (hL : LoopRn ρ) (block : Dim3) (ps : List ParamSpec) (pr : PureRegs) (i : Instr)
    (D : Bool) :
    pureStepInstr block ps (rnR ρ pr) i D =
      (pureStepInstr block ps pr i D).map (fun x => (rnR ρ x.1, x.2.map (rnRd ρ))) := by
  have hdV : ∀ v, paramSpecIntVar ps (ρ v) = paramSpecIntVar ps v := hL.cls (by intros; rfl)
  have hnW : ∀ v, notWarpVar (ρ v) = notWarpVar v := hL.cls (by intros; rfl)
  have hdat : ∀ v, (ρ v).isData = v.isData := hL.cls (by intros; rfl)
  have hI := hL.initReg
  have m1 := fun f a => (rn_mk1 hL.inj f a).symm
  have m2 := fun f a b => (rn_mk2 hL.inj f a b).symm
  have sr := fun pr τ i v => (set_rn (ρ := ρ) pr τ i v).symm
  have m3 := fun f a b c => (pureMk3_rn hL f a b c).symm
  have ms := fun c t f => (mkSelpPure_rn hL.inj c t f).symm
  cases i <;> (try cases ‹Space›) <;> simp only [pureStepInstr, opnd_rn hL.inj hI, addr_rn hL.inj hI, pureMk1_eq, pureMk2_eq, m1, m2, m3, ms, sr, set_sreg_rn hL,
    isIntOnly_rn hdV, isTotalInt_rn hdV, isTotalInt_rn hnW, isDataNonIntTerm_rn, isSelpHead_rn, isScalar32ValTerm_rn,
    intValued_rn, dependsOnRun_rn hdat, sregTerm_rn hL]
  all_goals (try split_ifs) <;> (try rfl)
  all_goals (repeat' split) <;> simp only [opnd_rn hL.inj hI, addr_rn hL.inj hI, pureMk1_eq, pureMk2_eq, m1, m2, m3, ms, sr,
    set_sreg_rn hL, isIntOnly_rn hdV, isTotalInt_rn hdV, isTotalInt_rn hnW, dependsOnRun_rn hdat, ← rn_app2,
    Option.map_some, Option.map_none] <;> (try split_ifs) <;> (try rfl)
  all_goals (try (rename_i _ o1 hA h1 _ o2 hB h2; rw [hB] at hA; obtain rfl : o2 = o1 := (by simpa using hA); first | exact absurd h1 h2 | exact absurd h2 h1))
  all_goals (try (simp_all [rn_eq_const]; done))
  all_goals simp_all [rn_eq_const, foldl_set_rn, pureParamValue_rn hL, globalInitCellTerm_rn hL, vecCellTermPure_rn hL,
    set_rn, rnRd, List.map_map, Function.comp_def]


end Sol.TcAny
