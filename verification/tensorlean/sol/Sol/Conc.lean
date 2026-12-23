import Reconstruct.PureCert

/-!
# Replacing a register's term by its constant value

For a fixed launch, a thread's index and the launch's integer parameters are known numbers.
`concTerm ce t` replaces `t` by `.const z` when `t` evaluates to `z` under the partial integer
valuation `ce`. If `ce` agrees with the thread's environment, the register value that `t`
describes is also described by `.const z` (`readsVal_conc`), so a `SymStmt` derivation can be
weakened to use the constant. Integer operations on constants fold (`SymTerm.mk2`), which is
how a runtime division becomes a constant.
-/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def concTerm (ce : Var → Option ℤ) (t : SymTerm) : SymTerm :=
  match t with
  | .const _ => t
  | _ => match t.eval ce with
    | some z => .const z
    | none => t

private theorem scratch_eval_r1' (w : Width) (v1 : Val 𝕜) (rest : List (Val 𝕜)) :
    (Scratch.thread (v1 :: rest)).eval (Scratch.r (τ := .bits w) 1) = v1 := by
  cases w <;> rfl

private theorem fn1_trunc16_int (M₀ : Mem 𝕜) (z : ℤ) (hz : (Val.int z : Val 𝕜).IntFits .w32) :
    Fn1.evalVal M₀ trunc16Fn (.int z) = some (Val.int (z % 2 ^ Width.w16.bits) : Val 𝕜) := by
  have hrun : Fn1.evalVal M₀ trunc16Fn (.int z) =
      Scratch.run (.cvt none {} (.int false .w16) (.int false .w32) .w16 .w32 ⟨0⟩ (Scratch.r 1))
        (.bits .w16) 0 [(.int z : Val 𝕜)] := rfl
  rw [hrun]
  simp only [Scratch.run, exec, scratch_eval_r1', Val.chop_self, withSome, Bool.false_eq_true, ↓reduceIte,
    CTy.width, CTy.ity, Width.double?, reduceCtorEq, and_false]
  simp only [Val.bits?, ITy.widen, ↓reduceIte, Thread.next, Thread.set, RegFile.get_set_self]

theorem readsValBits32_const_of_agree (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) {z : ℤ} {v : Val 𝕜}
    (ha : Val.Agree .w32 (.int z) v) (hf : (Val.int z : Val 𝕜).IntFits .w32) :
    ReadsValBits32 envV M₀ (.const z) v := by
  refine ⟨fun u hu => by simp only [SymTerm.evalVal, Option.some.injEq] at hu; subst hu; exact ⟨ha, hf⟩,
    ?_, ?_, ?_⟩
  · intro c hc u hu
    have hm := ha.half_agree (w := .w32) (h := .w16) rfl hf false
    rw [hc] at hm
    simp only [Val.half, Bool.false_eq_true, ↓reduceIte] at hm
    simp only [SymTerm.mk1, Fn1.eval, PackTy.part, SymTerm.evalVal, Option.some.injEq] at hu; subst hu
    exact hm
  · intro c hc u hu
    have hm := ha.half_agree (w := .w32) (h := .w16) rfl hf true
    rw [hc] at hm
    simp only [Val.half, ↓reduceIte] at hm
    simp only [SymTerm.mk1, Fn1.eval, PackTy.part, SymTerm.evalVal, Option.some.injEq] at hu; subst hu
    exact hm
  · intro c hc u hu
    have hch := ha.chop_agree_of_le (sw := .w32) (st := .w16) (by decide) hf
    rw [hc] at hch
    have hchU : Val.chop (𝕜 := 𝕜) .w32 .w16 (.int z) = some (.int (z % 2 ^ Width.w16.bits)) := by
      simp [Val.chop, Width.halves, Width.bits, Val.half]
    rw [hchU] at hch
    simp only [SymTerm.mk1, Fn1.eval, Fn1.isData, Bool.true_or, ↓reduceIte, SymTerm.evalVal, Option.bind_some] at hu
    change Fn1.evalVal M₀ trunc16Fn (.int z) = some u at hu
    rw [fn1_trunc16_int M₀ z hf, Option.some.injEq] at hu
    subst hu; exact hch

theorem readsValBits64_const_of_agree (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) {z : ℤ} {v : Val 𝕜}
    (ha : Val.Agree .w64 (.int z) v) (hf : (Val.int z : Val 𝕜).IntFits .w64) :
    ReadsValBits64 envV M₀ (.const z) v := by
  refine ⟨fun u hu => by simp only [SymTerm.evalVal, Option.some.injEq] at hu; subst hu; exact ⟨ha, hf⟩,
    ?_, ?_⟩
  · intro c hc
    have hm := ha.half_agree (w := .w64) (h := .w32) rfl hf false
    rw [hc] at hm
    simp only [Val.half, Bool.false_eq_true, ↓reduceIte] at hm
    simp only [SymTerm.mk1, Fn1.eval, PackTy.part]
    exact readsValBits32_const_of_agree envV M₀ hm.1 hm.2
  · intro c hc
    have hm := ha.half_agree (w := .w64) (h := .w32) rfl hf true
    rw [hc] at hm
    simp only [Val.half, ↓reduceIte] at hm
    simp only [SymTerm.mk1, Fn1.eval, PackTy.part]
    exact readsValBits32_const_of_agree envV M₀ hm.1 hm.2

theorem readsValBits128_const_of_agree (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) {z : ℤ} {v : Val 𝕜}
    (ha : Val.Agree .w128 (.int z) v) (hf : (Val.int z : Val 𝕜).IntFits .w128) :
    ReadsValBits envV M₀ .w128 (.const z) v := by
  refine ⟨fun u hu => by simp only [SymTerm.evalVal, Option.some.injEq] at hu; subst hu; exact ⟨ha, hf⟩,
    ?_, ?_⟩
  · intro c hc
    have hm := ha.half_agree (w := .w128) (h := .w64) rfl hf false
    rw [hc] at hm
    simp only [Val.half, Bool.false_eq_true, ↓reduceIte] at hm
    simp only [SymTerm.mk1, Fn1.eval, PackTy.part]
    exact readsValBits64_const_of_agree envV M₀ hm.1 hm.2
  · intro c hc
    have hm := ha.half_agree (w := .w128) (h := .w64) rfl hf true
    rw [hc] at hm
    simp only [Val.half, ↓reduceIte] at hm
    simp only [SymTerm.mk1, Fn1.eval, PackTy.part]
    exact readsValBits64_const_of_agree envV M₀ hm.1 hm.2

/-- A register described by a term that evaluates to the integer `z` is described by `.const z`. -/
theorem readsVal_const_of_eval {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {τ : Ty} {t : SymTerm}
    {v : τ.Holds 𝕜} {z : ℤ} (hr : ReadsVal envV M₀ τ t v) (he : t.evalVal envV M₀ = some (.int z)) :
    ReadsVal envV M₀ τ (.const z) v := by
  cases τ with
  | pred =>
    intro u hu; simp only [SymTerm.evalVal, Option.some.injEq] at hu; subst hu; exact hr _ he
  | bits w =>
    have hd := hr.direct (.int z) he
    cases w with
    | w8 | w16 =>
      intro u hu; simp only [SymTerm.evalVal, Option.some.injEq] at hu; subst hu; exact hd
    | w32 => exact readsValBits32_const_of_agree envV M₀ hd.1 hd.2
    | w64 => exact readsValBits64_const_of_agree envV M₀ hd.1 hd.2
    | w128 => exact readsValBits128_const_of_agree envV M₀ hd.1 hd.2

/-- `ce` is a partial integer valuation that agrees with the thread's environment `envV`. -/
structure ConcSound (ce : Var → Option ℤ) (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) : Prop where
  var : ∀ x z, ce x = some z → envV x = some (.int z)
  cell : ∀ a w z, ce (.initCell a w) = some z → 0 ≤ a ∧ M₀.load a.toNat w = some (.int z)

theorem readsVal_concTerm {ce : Var → Option ℤ} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (hce : ConcSound ce envV M₀) {τ : Ty} {t : SymTerm} {v : τ.Holds 𝕜}
    (hr : ReadsVal envV M₀ τ t v) : ReadsVal envV M₀ τ (concTerm ce t) v := by
  unfold concTerm
  split
  · exact hr
  · split
    · rename_i z hz
      exact readsVal_const_of_eval hr (SymTerm.evalVal_of_eval M₀ hce.var hce.cell t hz)
    · exact hr

open PtxSem.Symbolic.Reconstruct.PureCert in
def concRegs (ce : Var → Option ℤ) (pr : PureRegs) : PureRegs :=
  { pr with entries := pr.entries.map fun kv => (kv.1, concTerm ce kv.2) }

theorem lookup_map_snd {α β : Type} [BEq α] (f : β → β) :
    ∀ (l : List (α × β)) (k : α), (l.map fun kv => (kv.1, f kv.2)).lookup k = (l.lookup k).map f
  | [], _ => rfl
  | (a, b) :: l, k => by
    simp only [List.map_cons, List.lookup]
    split <;> simp_all [lookup_map_snd f l k]

open PtxSem.Symbolic.Reconstruct.PureCert in
theorem describesVal_concRegs {ce : Var → Option ℤ} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (hce : ConcSound ce envV M₀) (pr : PureRegs) (rf : RegFile 𝕜)
    (h : pr.toSymRegs.DescribesVal envV M₀ rf) : (concRegs ce pr).toSymRegs.DescribesVal envV M₀ rf := by
  intro τ k
  have hk := h τ k
  rw [PureRegs.toSymRegs_get] at hk ⊢
  simp only [PureRegs.get, concRegs, lookup_map_snd] at hk ⊢
  cases hl : pr.entries.lookup (tyCode τ, k) with
  | none => simp only [hl, Option.map_none, Option.getD_none] at hk ⊢; exact hk
  | some t => simp only [hl, Option.map_some, Option.getD_some] at hk ⊢; exact readsVal_concTerm hce hk

/-! ## Any register-term map that keeps readings -/

/-- `rm` keeps every register reading in environment `envV`. -/
def RegMapSound (rm : SymTerm → SymTerm) (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) : Prop :=
  ∀ (τ : Ty) (t : SymTerm) (v : τ.Holds 𝕜), ReadsVal envV M₀ τ t v → ReadsVal envV M₀ τ (rm t) v

open PtxSem.Symbolic.Reconstruct.PureCert in
def mapRegs (rm : SymTerm → SymTerm) (pr : PureRegs) : PureRegs :=
  { pr with entries := pr.entries.map fun kv => (kv.1, rm kv.2) }

open PtxSem.Symbolic.Reconstruct.PureCert in
theorem describesVal_mapRegs {rm : SymTerm → SymTerm} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (hrm : RegMapSound rm envV M₀) (pr : PureRegs) (rf : RegFile 𝕜)
    (h : pr.toSymRegs.DescribesVal envV M₀ rf) : (mapRegs rm pr).toSymRegs.DescribesVal envV M₀ rf := by
  intro τ k
  have hk := h τ k
  rw [PureRegs.toSymRegs_get] at hk ⊢
  simp only [PureRegs.get, mapRegs, lookup_map_snd] at hk ⊢
  cases hl : pr.entries.lookup (tyCode τ, k) with
  | none => simp only [hl, Option.map_none, Option.getD_none] at hk ⊢; exact hk
  | some t => simp only [hl, Option.map_some, Option.getD_some] at hk ⊢; exact hrm τ t _ hk

theorem regMapSound_concTerm {ce : Var → Option ℤ} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (hce : ConcSound ce envV M₀) : RegMapSound (concTerm ce) envV M₀ :=
  fun _ _ _ h => readsVal_concTerm hce h

theorem regMapSound_comp {f g : SymTerm → SymTerm} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (hf : RegMapSound f envV M₀) (hg : RegMapSound g envV M₀) : RegMapSound (g ∘ f) envV M₀ :=
  fun τ t v h => hg τ (f t) v (hf τ t v h)

theorem regMapSound_id {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} : RegMapSound id envV M₀ :=
  fun _ _ _ h => h

end Sol
