import Sol.Tc.GemmChecksG

/-! # The kernel checks of one K, as tactics

`gemm_checks s l` proves `Checks` for the K in scope from the checks `s`, `l` of the trace's stretches, which are
in files of their own because each takes minutes. `kchunk m` checks a fact about every place in runs of `m` places, so that the kernel's memory
stays small. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc
open Sol.Tc.GemmRunG Sol.Tc.GemmPosG

namespace Sol.Tc

theorem all_chunk (m : Nat) [NeZero m] {n : Nat} {p : Nat → Bool}
    (h : ∀ c, c < n / m + 1 → (List.range' (m * c) m).all (fun k => decide (n ≤ k) || p k) = true) :
    (List.range n).all p = true := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  refine List.all_eq_true.mpr fun k hk => ?_
  have hk := List.mem_range.mp hk
  have := List.all_eq_true.mp (h (k / m) (Nat.lt_succ_of_le (Nat.div_le_div_right hk.le))) k
    (List.mem_range'_1.mpr ⟨Nat.mul_div_le k m, by have := Nat.div_add_mod k m; have := Nat.mod_lt k hm; omega⟩)
  simpa [Nat.not_le.mpr hk] using this

/-- Two checked stretches, one after the other, make one. -/
theorem stretchTabOK_append {α : Type} [DecidableEq α] {B : Stmt}
    {iexec : PureRegs → GInstr → Option PureExecResult} {dec : SymTerm → Option Bool} {info : CSt → α}
    {m : Nat} {c : CSt} {t' : List α} :
    ∀ {n : Nat} {a b : CSt} {t : List α}, stretchTabOK B iexec dec info n a b t = true →
      stretchTabOK B iexec dec info m b c t' = true → stretchTabOK B iexec dec info (n + m) a c (t ++ t') = true
  | 0, a, b, t, h1, h2 => by
    simp only [stretchTabOK, Bool.and_eq_true, List.isEmpty_iff] at h1
    obtain ⟨h1, rfl⟩ := h1
    rw [cstEq_eq h1, Nat.zero_add, List.nil_append]; exact h2
  | n + 1, a, b, t, h1, h2 => by
    rw [Nat.succ_add]
    unfold stretchTabOK at h1 ⊢
    split at h1
    · next x tab' a' r hct =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨hx, hrest⟩ := h1
      simp only [List.cons_append, hct, hx, decide_true, Bool.true_and]
      exact stretchTabOK_append hrest h2
    · cases h1

/-- Splits `∀ c, c < N → P c` into its `N` cases; `N` may be any closed number. -/
elab "kcases" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let .forallE _ _ b _ ← Lean.instantiateMVars (← g.getType') | throwError "kcases: not a bounded statement"
  let N := b.bindingDomain!.appArg!
  let some n := (← Lean.Meta.whnf N).rawNatLit? <|> (← Lean.Meta.getNatValue? (← Lean.Meta.whnf N))
    | throwError "kcases: the bound is not a number"
  Lean.Elab.Tactic.evalTactic
    (← `(tactic| (show ∀ c, c < $(Lean.Syntax.mkNumLit (toString n)) → _; intro c hc; interval_cases c)))

/-- Checks each case by a kernel evaluation. -/
macro "keach" : tactic => `(tactic| (kcases <;> decide +kernel))

/-- Checks `(List.range n).all p = true` in runs of `m`. -/
macro "kchunk " m:num : tactic => `(tactic| (refine Sol.Tc.all_chunk $m ?_; keach))

/-- The proof of `Checks`, from the checked stretches of the trace. -/
macro "gemm_checks " s:term:max l:term:max : term => `({
    stretch_ok := $s
    stretch_last := $l
    nT_ge := by decide +kernel
    nT_le := by decide +kernel
    KK_eq := by decide +kernel
    nH_le := by decide +kernel
    ck_zero := by decide +kernel
    cEnd_fr := by decide +kernel
    bars_at := by keach
    bars_late := by keach
    bars_mem := by decide +kernel
    cpa_range := by decide +kernel
    cpa_len := by decide +kernel
    ldm_len := by decide +kernel
    mmaSites_len := by decide +kernel
    epi_wrOK_ok := by keach
    grid_ok := by keach
    outPart_ok := by keach
    placesOK_ok := by kchunk 1000
    ph7OK_ok := by kchunk 1000
    lateOK_ok := by decide +kernel
    startOK_ok := by kchunk 1000
    stepsOK_ok := by kchunk 1000
    keysOK_ok := by decide +kernel
    frOK_ok := by kchunk 1000
    ph_end := by decide +kernel
    stvOK_ok := by kchunk 1000
    cpaLOK_ok := by decide +kernel
    alOK_ok := by kchunk 32
    slotsOK_ok := by decide +kernel
    ldmLOK_ok := by decide +kernel
    ldPosOK_ok := by kchunk 1000
    ldOK_ok := by kchunk 12
    lwMono_ok := by kchunk 1000
    phLow_ok := by kchunk 1000
    ldIdxOK_ok := by decide +kernel
    mmaLOK_ok := by decide +kernel
    ldSitePhOK_ok := by decide +kernel
    mmaPosOK_ok := by kchunk 1000
    mmaSitePhOK_ok := by decide +kernel
    mmaShapeOK_ok := by decide +kernel
    ldTabOK_ok := by decide +kernel
    shflPosOK_ok := by kchunk 1000
    stwLOK_ok := by decide +kernel
    ldvLOK_ok := by decide +kernel
    stAlOK_ok := by decide +kernel
    stSlotsOK_ok := by decide +kernel
    wrLen_ok := by decide +kernel
    stPlOK_ok := by decide +kernel
    ldPlOK_ok := by kchunk 1000
    ph8OK_ok := by kchunk 1000
    cpaCellOK_ok := by decide +kernel
    stvAt_ok := by decide +kernel
    stvPlOK_ok := by exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, by kchunk 1000⟩
    tabOK_ok := by decide +kernel
    cpaKeyOK_ok := by decide +kernel
    srcTOK_ok := by exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, by kchunk 32⟩
    rowOK_ok := by kchunk 32
    ldKeyOK_ok := by decide +kernel
    opOK_ok := by decide +kernel
    rowTOK_ok := by decide +kernel
    wrT2OK_ok := by decide +kernel
    wrLitOK_ok := by decide +kernel
    wrAtOK_ok := by decide +kernel
    coverOK_ok := by decide +kernel
    stwTreesOK_ok := by decide +kernel
    range256 := by decide +kernel
    treesOK_ok := by decide +kernel
    cvtOK_ok := by decide +kernel
    leafRowsOK_ok := by kchunk 32 })

end Sol.Tc
