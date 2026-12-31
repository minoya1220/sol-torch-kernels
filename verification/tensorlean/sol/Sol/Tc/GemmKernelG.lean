import Sol.Tc.GemmChecksG
import Sol.Tc.Lit

/-! # The kernel checks of one K, as tactics

`gemm_checks s l` proves `Checks` for the K in scope from the checks `s`, `l` of the trace's stretches, which are
in files of their own because each takes minutes. `kchunk m` checks a fact about every index in runs of `m`, so that the
kernel's memory stays small. The facts about every place of the trace are checked together, 200 places at a time
(`fused`): most of their time is looking the places up in the table, and the kernel then does that once. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc
open Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG
open Sol.Tc.GemmEpiG Sol.Tc.GemmAddrG Sol.Tc.GemmEnvG Sol.Tc.GemmEpiTabG Sol.Tc.GemmIexG
open Sol.Tc.GemmInstrG Sol.Tc.GemmGridG Sol.Tc.GemmFragG Sol.Tc.GemmOutG
open Sol.Tc.GemmErrG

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

/-- A check of a list, from checks of `s` items at a time. -/
theorem all_parts {α : Type} (s : Nat) [NeZero s] {l : List α} {f : α → Bool} {n : Nat} (hn : (l.length ≤ s * n))
    (h : ∀ j < n, ((l.drop (s * j)).take s).all f = true) : l.all f = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have hj : i / s < n := Nat.div_lt_of_lt_mul (hi.trans_le hn)
  have hm := Nat.div_add_mod i s
  refine List.all_eq_true.mp (h _ hj) _ (List.mem_iff_getElem.mpr ⟨i % s, ?_, ?_⟩)
  · simp only [List.length_take, List.length_drop]
    have := Nat.mod_lt i hs; omega
  · simp only [List.getElem_take, List.getElem_drop, hm]

/-- The checks `(List.range q.1).all q.2` of `L`, on places `m c` to `m c + m - 1`. -/
def fusedAt (L : List (Nat × (Nat → Bool))) (m c : Nat) : Bool :=
  L.all fun q => (List.range' (m * c) m).all fun k => decide (q.1 ≤ k) || q.2 k

/-- Every check of `L`, one after the other. -/
def FusedP : List (Nat × (Nat → Bool)) → Prop
  | [] => True
  | q :: L => (List.range q.1).all q.2 = true ∧ FusedP L

theorem fusedP_of : ∀ {L : List (Nat × (Nat → Bool))}, (∀ q ∈ L, (List.range q.1).all q.2 = true) → FusedP L
  | [], _ => trivial
  | q :: _, h => ⟨h q (.head _), fusedP_of fun r hr => h r (.tail _ hr)⟩

theorem fused (m : Nat) [NeZero m] (N : Nat) {L : List (Nat × (Nat → Bool))} (hN : (L.all fun q => decide (q.1 ≤ N)) = true)
    (h : ∀ c, c < N / m + 1 → fusedAt L m c = true) : FusedP L :=
  fusedP_of fun q hq => all_chunk m fun c hc => List.all_eq_true.mp
    (h c (hc.trans_le (Nat.succ_le_succ (Nat.div_le_div_right (of_decide_eq_true (List.all_eq_true.mp hN q hq)))))) q hq

open Lean Meta Elab Term in
/-- `kpred% f`, for a check `f` that is `(List.range n).all p`, alone or beside an `&&`: the pair `(n, p)`. -/
elab "kpred% " t:term : term => do
  let rec find (e : Expr) (fuel : Nat) : MetaM (Option Expr) := do
    let e := e.headBeta
    match fuel, e.getAppFnArgs with
    | _, (``List.all, #[_, l, p]) =>
      match l.getAppFnArgs with
      | (``List.range, #[n]) => return some (← mkAppM ``Prod.mk #[n, p])
      | _ => return none
    | f + 1, (``and, #[a, b]) => return (← find a f) <|> (← find b f)
    | f + 1, _ => match ← unfoldDefinition? e with
      | some e' => find e' f
      | none => return none
    | 0, _ => return none
  let some r ← find (← instantiateMVars (← elabTermAndSynthesize t none)) 4 | throwError "kpred%: no check over places in {t}"
  return r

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

deriving instance Lean.ToExpr for Width
deriving instance Lean.ToExpr for SymGlobalWrite

open Lean Meta Elab in
/-- Proves `e = some ?v`: evaluates `e` with the compiled code, takes the value written out as `?v`, and has the kernel
check the equation as a lemma of its own. What needs `v` then reads it and does not compute it again. -/
elab "eval_some" : tactic => Tactic.withMainContext do
  let g ← Tactic.getMainGoal
  let some (ty, e, r) := (← instantiateMVars (← g.getType)).eq? | throwError "eval_some: not an equation"
  let v ← unsafe evalExpr Expr (mkConst ``Expr) (← mkAppM ``toExpr #[e])
  let .app _ v := v | throwError "eval_some: the value is none"
  let v ← mkAuxDefinitionFor (← mkAuxDeclName `lit) v
  unless ← isDefEq r (← mkAppM ``some #[v]) do throwError "eval_some: not of the form `e = some ?v`"
  let n ← mkAuxDeclName `lit_eq
  addDecl (.thmDecl { name := n, levelParams := [], type := ← mkEq e (← mkAppM ``some #[v]), value := ← mkEqRefl e })
  let _ := ty
  g.assign (mkConst n)

/-- `GemmGridG.wrOK`, from the writes of the four steps written out. -/
theorem wrOK_of [GK] {l1 l2 l3 l4 : List SymGlobalWrite} (h1 : wrList 896 = some l1) (h2 : wrList 919 = some l2)
    (h3 : wrList 942 = some l3) (h4 : wrList 962 = some l4) (h : ∀ a < 4, wrCheck a (l1 ++ l2 ++ l3 ++ l4) = true)
    (a : Nat) (ha : a < 4) : GemmGridG.wrOK a = true := by
  unfold GemmGridG.wrOK
  simp only [h1, h2, h3, h4]
  exact h a ha

/-- `wrLitOK`, from the same writes. -/
theorem wrLitOK_of [GK] {l1 l2 l3 l4 : List SymGlobalWrite} (h1 : wrList 896 = some l1) (h2 : wrList 919 = some l2)
    (h3 : wrList 942 = some l3) (h4 : wrList 962 = some l4) (h : (wrLitG.length == (l1 ++ l2 ++ l3 ++ l4).length &&
      (List.zip wrLitG (l1 ++ l2 ++ l3 ++ l4)).all fun (p, w) => symTermEq p.1 w.addr && symTermEq p.2 w.val) = true) :
    wrLitOK = true := by
  unfold wrLitOK
  simp only [h1, h2, h3, h4]
  exact h

/-- The checks about every place, evaluated together. -/
macro "gemm_places" : term => `(
    fused 200 (578 * GK.nT + 965)
    (L := [kpred% placesOK, kpred% ph7OK, kpred% stepsOK, kpred% ldPosOK, kpred% lwMono, kpred% phLow,
      kpred% mmaPosOK, kpred% shflPosOK, kpred% ldPlOK, kpred% ph8OK, kpred% stvPlOK])
    (by decide +kernel) (by keach))

/-- The proof of `Checks`, from the checked stretches of the trace. -/
macro "gemm_checks " s:term:max l:term:max : term => `(
    have h := gemm_places
    have hw1 : wrList 896 = some _ := by eval_some
    have hw2 : wrList 919 = some _ := by eval_some
    have hw3 : wrList 942 = some _ := by eval_some
    have hw4 : wrList 962 = some _ := by eval_some
    {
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
    cpa_len := by decide +kernel
    ldm_len := by decide +kernel
    mmaSites_len := by decide +kernel
    epi_wrOK_ok := by keach
    grid_ok := fun a ha =>
      ⟨wrOK_of hw1 hw2 hw3 hw4 (by keach) a ha, by revert a; keach⟩
    outPart_ok := by kcases <;> (unfold outPart; exact all_parts 4 (n := 4) (by decide +kernel) (by keach))
    placesOK_ok := h.1
    ph7OK_ok := h.2.1
    lateOK_ok := by decide +kernel
    stepsOK_ok := h.2.2.1
    ldmLOK_ok := by decide +kernel
    ldPosOK_ok := h.2.2.2.1
    ldOK_ok := by kchunk 12
    lwMono_ok := h.2.2.2.2.1
    phLow_ok := h.2.2.2.2.2.1
    ldIdxOK_ok := by decide +kernel
    mmaLOK_ok := by decide +kernel
    ldSitePhOK_ok := by decide +kernel
    mmaPosOK_ok := h.2.2.2.2.2.2.1
    mmaSitePhOK_ok := by decide +kernel
    mmaShapeOK_ok := by decide +kernel
    ldTabOK_ok := by decide +kernel
    shflPosOK_ok := h.2.2.2.2.2.2.2.1
    stwLOK_ok := by decide +kernel
    ldvLOK_ok := by decide +kernel
    stAlOK_ok := by decide +kernel
    stSlotsOK_ok := by decide +kernel
    wrLen_ok := by decide +kernel
    stPlOK_ok := by decide +kernel
    ldPlOK_ok := h.2.2.2.2.2.2.2.2.1
    ph8OK_ok := h.2.2.2.2.2.2.2.2.2.1
    stvPlOK_ok := Bool.and_eq_true_iff.mpr ⟨by decide +kernel, h.2.2.2.2.2.2.2.2.2.2.1⟩
    tabOK_ok := by decide +kernel
    cpaKeyOK_ok := by decide +kernel
    srcTOK_ok := by exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, by kchunk 32⟩
    rowOK_ok := by kchunk 32
    ldKeyOK_ok := by decide +kernel
    opOK_ok := by decide +kernel
    rowTOK_ok := by decide +kernel
    wrT2OK_ok := by decide +kernel
    wrLitOK_ok := wrLitOK_of hw1 hw2 hw3 hw4 (by decide +kernel)
    coverOK_ok := by decide +kernel
    stwTreesOK_ok := by decide +kernel
    range256 := by decide +kernel
    treesOK_ok := by decide +kernel
    cvtOK_ok := by decide +kernel
    leafRowsOK_ok := by kchunk 32 })

end Sol.Tc
