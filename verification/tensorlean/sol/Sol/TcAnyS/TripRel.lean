import Sol.TcAnyS.KS
import Sol.Conc

/-! # The K = 512 three-trip relation

How the registers three trips on relate to those now: the loop's tensor-core values renamed by 768
places; the trip register and loop counter 3 on, the column offset 192 on, the global offset 384 on;
the eight copy addresses (a loop-invariant base plus the global offset) 384 on in their constant;
the accumulators any sums. Here: the relation and what the register rewrite does to it. -/

namespace Sol.TcAnyS
open Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert

/-- An accumulator: a floating-point operation at the head. -/
def IsAcc : SymTerm → Bool
  | .app2 (.fbin ..) _ _ => true
  | _ => false

/-- The eight copy-address registers. -/
def addrKey (k : RegKey) : Bool := k.1 == 4 && 61 ≤ k.2 && k.2 ≤ 68

/-- The registers that hold terms in K: the loop counter `%r630` (minus the tile count plus the
trip), the copy-issue predicate `%p43` and the loop-guard predicate `%p45`. -/
def ktKey (k : RegKey) : Bool := k == (3, 630) || k == (0, 43) || k == (0, 45)

/-- Three increments by one, as the loop counter's term grows over three trips. -/
def nest3 (t : ITy) (X : SymTerm) : SymTerm :=
  .app2 (.ibin .add t) (.app2 (.ibin .add t) (.app2 (.ibin .add t) X (.const 1)) (.const 1)) (.const 1)

/-- The image three trips on of a K-term register's term, where it has the expected shape. -/
def ktMap (k : RegKey) (x : SymTerm) : Option SymTerm :=
  if k = (3, 630) then
    match x with
    | .app2 (.ibin .add t) _ (.const 1) => some (nest3 t x)
    | _ => none
  else if k = (0, 43) then
    match x with
    | .app2 f (.const z) R => some (.app2 f (.const (z + 3)) (rn (ρL 768) R))
    | _ => none
  else
    match x with
    | .app2 f X c => match X with
      | .app2 (.ibin .add t) _ (.const 1) => some (.app2 f (nest3 t X) c)
      | _ => none
    | _ => none

/-- The relation on one register. -/
def KeyRel (k : RegKey) (x y : SymTerm) : Prop :=
  if k = (3, 668) then ∃ z, x = .const z ∧ y = .const (z + 3)
  else if k = (3, 631) then ∃ z, x = .const z ∧ y = .const (z + 192)
  else if k = (4, 60) then ∃ z, x = .const z ∧ y = .const (z + 384)
  else if addrKey k then ∃ t X c, x = .app2 (.ibin .add t) X (.const c) ∧
    y = .app2 (.ibin .add t) (rn (ρL 768) X) (.const (c + 384)) ∧
    Sol.TcKS.GemmRunG.uniP x = x ∧ Sol.TcKS.GemmRunG.uniP y = y
  else if ktKey k then ktMap k x = some y ∧
    Sol.TcKS.GemmRunG.uniP x = x ∧ Sol.TcKS.GemmRunG.uniP y = y
  else if IsAcc x then IsAcc y = true
  else y = rn (ρL 768) x

/-- The relation on register files. -/
def TripRel (a b : PureRegs) : Prop :=
  a.base = b.base ∧ a.entries.map (·.1) = b.entries.map (·.1) ∧
    ∀ τ i, KeyRel (tyCode τ, i) (a.get τ i) (b.get τ i)

open Sol.Tc.Poly in
theorem pev_fbin (C : Ctx) (op : FBin) (m : FMods) (t : FTy) (a b : SymTerm) :
    pev C (.app2 (.fbin op m t) a b) = none := by
  simp only [pev, Option.bind_eq_bind]
  cases pev C a <;> cases pev C b <;> simp only [Option.bind_none, Option.bind_some]
  rename_i p q
  cases asConst p <;> cases asConst q <;> rfl

open Sol.TcKS.GemmRunG in
theorem uniP_acc {x : SymTerm} (h : IsAcc x = true) : uniP x = x := by
  cases x with
  | app2 f a b =>
    cases f <;> simp only [IsAcc, reduceCtorEq] at h
    exact uniP_of_pev_none (pev_fbin _ _ _ _ _ _) (pev_fbin _ _ _ _ _ _)
  | _ => simp [IsAcc] at h

theorem lookup_mapRegs (rm : SymTerm → SymTerm) (pr : PureRegs) (k : RegKey) :
    (Sol.mapRegs rm pr).entries.lookup k = (pr.entries.lookup k).map rm := by
  simp only [Sol.mapRegs]
  induction pr.entries with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons, List.lookup]
    cases k == e.1 <;> simp [ih]

theorem lookup_isSome_of_keys {l₁ l₂ : List (RegKey × SymTerm)} (h : l₁.map (·.1) = l₂.map (·.1)) (k : RegKey) :
    (l₁.lookup k).isSome = (l₂.lookup k).isSome := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => rfl | cons => simp at h
  | cons e l ih =>
    cases l₂ with
    | nil => simp at h
    | cons e' l' =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.lookup, h.1]
      cases k == e'.1 <;> simp [ih h.2]

theorem isAcc_foldl {α : Type} (f : SymTerm → α → SymTerm) (hf : ∀ acc x, IsAcc (f acc x) = false)
    (l : List α) (a : SymTerm) (ha : IsAcc a = false) : IsAcc (l.foldl f a) = false := by
  induction l generalizing a with
  | nil => exact ha
  | cons x l ih => exact ih _ (hf _ _)

open Sol.TcKS.GemmRunG in
theorem isAcc_atomT (i : Nat) : IsAcc (atomT i) = false := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl

open Sol.TcKS.GemmRunG in
theorem isAcc_monoT (m : Sol.Tc.Poly.Mono) (c : Int) : IsAcc (monoT m c) = false := by
  unfold monoT
  split
  · exact isAcc_foldl _ (fun _ _ => rfl) _ _ (isAcc_atomT _)
  · exact isAcc_foldl _ (fun _ _ => rfl) _ _ rfl

open Sol.TcKS.GemmRunG in
theorem isAcc_toTerm (p : Sol.Tc.Poly.Poly) : IsAcc (toTerm p) = false := by
  have hs : ∀ (acc : SymTerm) (mc : Sol.Tc.Poly.Mono × Int),
      IsAcc (if 0 ≤ mc.2 then SymTerm.app2 (.ibin .add u64) acc (monoT mc.1 mc.2)
        else .app2 (.ibin .sub u64) acc (monoT mc.1 (-mc.2))) = false := by
    intro acc mc; split_ifs <;> rfl
  unfold toTerm
  split
  · rfl
  · split
    · split_ifs
      · exact isAcc_foldl _ hs _ _ (isAcc_monoT _ _)
      · exact isAcc_foldl _ hs _ _ rfl
    · rfl

open Sol.TcKS.GemmRunG in
theorem isAcc_uniP (x : SymTerm) : IsAcc (uniP x) = IsAcc x := by
  by_cases h : IsAcc x = true
  · rw [uniP_acc h]
  · simp only [Bool.not_eq_true] at h
    have hrb : ∀ p, IsAcc (rebuild x p) = false := by
      intro p; unfold rebuild; split
      · rfl
      · dsimp only; split_ifs
        · exact isAcc_toTerm p
        · exact h
    rw [h]
    unfold uniP
    split
    · exact h
    · split
      · exact hrb _
      · split
        · split_ifs
          · exact hrb _
          · exact h
        · exact h

open Sol.TcKS.GemmRunG in
theorem keyRel_uniP {k : RegKey} {x y : SymTerm} (h : KeyRel k x y) : KeyRel k (uniP x) (uniP y) := by
  unfold KeyRel at h ⊢
  split_ifs at h ⊢
  · obtain ⟨z, rfl, rfl⟩ := h; exact ⟨z, rfl, rfl⟩
  · obtain ⟨z, rfl, rfl⟩ := h; exact ⟨z, rfl, rfl⟩
  · obtain ⟨z, rfl, rfl⟩ := h; exact ⟨z, rfl, rfl⟩
  · obtain ⟨t, X, c, hx, hy, hux, huy⟩ := h
    exact ⟨t, X, c, by rw [hux, hx], by rw [huy, hy], by rw [hux, hux], by rw [huy, huy]⟩
  · obtain ⟨hm, hux, huy⟩ := h
    exact ⟨by rw [hux, huy, hm], by rw [hux, hux], by rw [huy, huy]⟩
  all_goals first
    | (rw [h, uniP_rn]; done)
    | (simp only [isAcc_uniP] at *; simp_all)

theorem tripRel_mapRegs {a b : PureRegs} (h : TripRel a b) :
    TripRel (Sol.mapRegs Sol.TcKS.GemmRunG.rmG a) (Sol.mapRegs Sol.TcKS.GemmRunG.rmG b) := by
  obtain ⟨hb, hk, hr⟩ := h
  refine ⟨hb, by simp only [Sol.mapRegs, List.map_map, Function.comp_def]; exact hk, ?_⟩
  intro τ i
  have hri := hr τ i
  have hs := lookup_isSome_of_keys hk (tyCode τ, i)
  simp only [PureRegs.get] at hri ⊢
  rw [lookup_mapRegs, lookup_mapRegs]
  cases ha : a.entries.lookup (tyCode τ, i) <;> cases hb' : b.entries.lookup (tyCode τ, i) <;>
    simp only [ha, hb', Option.isSome_none, Option.isSome_some, reduceCtorEq] at hs
  · simpa [ha, hb'] using hri
  · simp only [ha, hb', Option.getD_some, Option.map_some] at hri ⊢
    exact keyRel_uniP hri

/-- A register the relation treats by renaming. -/
def PlainKey (k : RegKey) : Prop := k ≠ (3, 668) ∧ k ≠ (3, 631) ∧ k ≠ (4, 60) ∧ addrKey k = false ∧
  ktKey k = false

theorem isAcc_rn (ρ : Var → Var) (x : SymTerm) : IsAcc (rn ρ x) = IsAcc x := by
  cases x with
  | app2 f a b => cases f <;> rfl
  | _ => rfl

theorem keyRel_plain {k : RegKey} (hk : PlainKey k) (v : SymTerm) : KeyRel k v (rn (ρL 768) v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hk
  unfold KeyRel
  simp only [h1, h2, h3, h4, h5, if_false, Bool.false_eq_true, isAcc_rn]
  split_ifs <;> trivial

theorem keys_assocSet (l₁ l₂ : List (RegKey × SymTerm)) (h : l₁.map (·.1) = l₂.map (·.1)) (k : RegKey)
    (v w : SymTerm) : (assocSet l₁ k v).map (·.1) = (assocSet l₂ k w).map (·.1) := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => rfl | cons => simp at h
  | cons e l ih =>
    cases l₂ with
    | nil => simp at h
    | cons e' l' =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [assocSet, h.1]
      split_ifs <;> simp [h.2, ih _ h.2]

theorem get_set (pr : PureRegs) (τ : Ty) (i : Nat) (v : SymTerm) (τ' : Ty) (j : Nat) :
    (pr.set τ i v).get τ' j = if (tyCode τ', j) == (tyCode τ, i) then v else pr.get τ' j := by
  simp only [PureRegs.get, PureRegs.set, lookup_assocSet]
  split <;> rfl

theorem tripRel_set {a b : PureRegs} (h : TripRel a b) {τ : Ty} {i : Nat} (hk : PlainKey (tyCode τ, i))
    (v : SymTerm) : TripRel (a.set τ i v) (b.set τ i (rn (ρL 768) v)) := by
  obtain ⟨hb, hks, hr⟩ := h
  refine ⟨hb, keys_assocSet _ _ hks _ _ _, ?_⟩
  intro τ' j
  rw [get_set, get_set]
  split
  · rename_i he
    have := beq_iff_eq.mp he
    rw [this]
    exact keyRel_plain hk v
  · exact hr τ' j

end Sol.TcAnyS
