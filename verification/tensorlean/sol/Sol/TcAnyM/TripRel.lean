import Sol.TcAnyS.TripRel
import Sol.TcAnyM.AccRel
import Sol.Conc

/-! # The K = 512 three-trip relation

How the registers three trips on relate to those now: the loop's tensor-core values renamed by 768
places; the trip register and loop counter 3 on, the column offset 192 on, the global offset 384 on;
the eight copy addresses (a loop-invariant base plus the global offset) 384 on in their constant;
the accumulators any sums. Here: the relation and what the register rewrite does to it. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert

/-- `j` increments by one, as the loop counter's term grows over `j` trips. -/
def nestN (t : ITy) : Nat → SymTerm → SymTerm
  | 0, X => X
  | j + 1, X => .app2 (.ibin .add t) (nestN t j X) (.const 1)

/-- The image three trips on of a K-term register's term, where it has the expected shape. -/
def ktMap (m : Nat) (k : RegKey) (x : SymTerm) : Option SymTerm :=
  if k = (3, 630) then
    match x with
    | .app2 (.ibin .add t) _ (.const 1) => some (nestN t (3 * m) x)
    | _ => none
  else if k = (0, 43) then
    match x with
    | .app2 f (.const z) R => some (.app2 f (.const (z + 3 * m)) (rn (ρL (768 * m)) R))
    | _ => none
  else
    match x with
    | .app2 f X c => match X with
      | .app2 (.ibin .add t) _ (.const 1) => some (.app2 f (nestN t (3 * m) X) c)
      | _ => none
    | _ => none

/-- The relation on one register. -/
def KeyRel (m : Nat) (k : RegKey) (x y : SymTerm) : Prop :=
  if k = (3, 668) then ∃ z, x = .const z ∧ y = .const (z + 3 * m)
  else if k = (3, 631) then ∃ z, x = .const z ∧ y = .const (z + 192 * m)
  else if k = (4, 60) then ∃ z, x = .const z ∧ y = .const (z + 384 * m)
  else if addrKey k then ∃ t X c, x = .app2 (.ibin .add t) X (.const c) ∧
    y = .app2 (.ibin .add t) (rn (ρL (768 * m)) X) (.const (c + 384 * m)) ∧
    Sol.TcKS.GemmRunG.uniP x = x ∧ Sol.TcKS.GemmRunG.uniP y = y
  else if ktKey k then ktMap m k x = some y ∧
    Sol.TcKS.GemmRunG.uniP x = x ∧ Sol.TcKS.GemmRunG.uniP y = y
  else if accKeyB k then IsAcc x = true ∧ accExt m x = some y
  else if IsAcc x then IsAcc y = true
  else y = rn (ρL (768 * m)) x

/-- The relation on register files. -/
def TripRel (m : Nat) (a b : PureRegs) : Prop :=
  a.base = b.base ∧ a.entries.map (·.1) = b.entries.map (·.1) ∧
    ∀ τ i, KeyRel m (tyCode τ, i) (a.get τ i) (b.get τ i)

open Sol.TcKS.GemmRunG in
theorem keyRel_uniP {m : Nat} {k : RegKey} {x y : SymTerm} (h : KeyRel m k x y) : KeyRel m k (uniP x) (uniP y) := by
  unfold KeyRel at h ⊢
  split_ifs at h ⊢
  · obtain ⟨z, rfl, rfl⟩ := h; exact ⟨z, rfl, rfl⟩
  · obtain ⟨z, rfl, rfl⟩ := h; exact ⟨z, rfl, rfl⟩
  · obtain ⟨z, rfl, rfl⟩ := h; exact ⟨z, rfl, rfl⟩
  · obtain ⟨t, X, c, hx, hy, hux, huy⟩ := h
    exact ⟨t, X, c, by rw [hux, hx], by rw [huy, hy], by rw [hux, hux], by rw [huy, huy]⟩
  · obtain ⟨hm, hux, huy⟩ := h
    exact ⟨by rw [hux, huy, hm], by rw [hux, hux], by rw [huy, huy]⟩
  · obtain ⟨hax, he⟩ := h
    have hy : IsAcc y = true := by
      obtain ⟨f, p, q, rfl⟩ : ∃ f p q, x = .app2 f p q := by
        cases x <;> simp [IsAcc] at hax; exact ⟨_, _, _, rfl⟩
      obtain ⟨p', q', rfl⟩ := accExt_head he
      cases f <;> simp_all [IsAcc]
    rw [uniP_acc hax, uniP_acc hy]
    exact ⟨hax, he⟩
  all_goals first
    | (rw [h, uniP_rn]; done)
    | (simp only [isAcc_uniP] at *; simp_all)

theorem tripRel_mapRegs {m : Nat} {a b : PureRegs} (h : TripRel m a b) :
    TripRel m (Sol.mapRegs Sol.TcKS.GemmRunG.rmG a) (Sol.mapRegs Sol.TcKS.GemmRunG.rmG b) := by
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

/-- A register the relation treats by renaming: not a shifted, address, K-term or chain register. -/
def PlainKeyM (k : RegKey) : Prop := PlainKey k ∧ accKeyB k = false

theorem keyRel_plain {m : Nat} {k : RegKey} (hk : PlainKeyM k) (v : SymTerm) : KeyRel m k v (rn (ρL (768 * m)) v) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hk
  unfold KeyRel
  simp only [h1, h2, h3, h4, h5, h6, if_false, Bool.false_eq_true, isAcc_rn]
  split_ifs <;> trivial

theorem tripRel_set {m : Nat} {a b : PureRegs} (h : TripRel m a b) {τ : Ty} {i : Nat} (hk : PlainKeyM (tyCode τ, i))
    (v : SymTerm) : TripRel m (a.set τ i v) (b.set τ i (rn (ρL (768 * m)) v)) := by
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

end Sol.TcAnyM
