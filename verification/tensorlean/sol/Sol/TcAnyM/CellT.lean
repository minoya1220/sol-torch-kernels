import Sol.TcAnyM.LaunchT

/-! # The copies' source cells for `T` tiles

Within a box of launches (at most `Z` batches, `T - 3 ≤ B9`) where the recorded copy sources read as
polynomials with bounds (`cpaCellOK Z B9`), every entry of the extended copy table `(TLx M).cpa` at
occurrence `n` values to an integer in `[0, 2^61 + 128 n]` (`cpaInv`): the trip shift only adds 384 to
the source's constant. So each copy's eight 16-bit cells are its source plus `2 j` (`cell_valT`). -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.GridBridge

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcKS.GemmRunG Sol.Tc.SymTc Sol.Tc.Poly

set_option linter.unusedSectionVars false

/-- The launch box: at most `Z` batches, K's symbol at most `B9`. -/
def BdZ (Z B9 : Nat) (i : Nat) : Nat := if i = 7 ∨ i = 8 then Z - 1 else if i = 9 then B9 else Bd i

def CZ (Z B9 t : Nat) : Ctx := ⟨vmapT t, BdZ Z B9⟩

/-- The sources' bound, before the trip shifts. -/
def Hc : Int := 2 ^ 61

/-- A source of the trip-shift shape has a 64-bit add and a small constant. -/
def shapeOK (S : SymTerm) (n : Nat) : Bool :=
  match S with
  | .app2 (.ibin .add t) _ (.const c) => t.width == .w64 && decide (0 ≤ c) && decide (c ≤ Hc + 128 * n) &&
      c % 16 == 0
  | _ => true

/-- The A tensor's end, `pA + 2 M K Z` bytes, and the B tensor's. -/
def endA : Poly := add (scale 16 (atom 4)) (scale 8192 (mul (mul mP zP) (add (const 3) (atom 9))))
def endB : Poly := add (scale 16 (atom 5)) (scale 8192 (mul (mul nP zP) (add (const 3) (atom 9))))

/-- The source at occurrence `n` in the A tensor: at least `pA`, and its copy `T - 3 - n` occurrences on
(`128` bytes each) still below the end. -/
def inAT (B : Nat → Nat) (p : Poly) (n : Nat) : Bool :=
  decide (0 ≤ (ival B (sub p (scale 16 (atom 4)))).1) &&
  decide (0 ≤ (ival B (sub endA (add p (add (scale 128 (atom 9)) (const (16 - 128 * (n : Int))))))).1)

def inBT (B : Nat → Nat) (p : Poly) (n : Nat) : Bool :=
  decide (0 ≤ (ival B (sub p (scale 16 (atom 5)))).1) &&
  decide (0 ≤ (ival B (sub endB (add p (add (scale 128 (atom 9)) (const (16 - 128 * (n : Int))))))).1)

/-- In A or B, as values. -/
def inABv (a : Nat → Int) (v : Int) (n : Nat) : Prop :=
  (16 * a 4 ≤ v ∧ v + 128 * a 9 + 16 - 128 * n ≤ eval a endA) ∨
  (16 * a 5 ≤ v ∧ v + 128 * a 9 + 16 - 128 * n ≤ eval a endB)

/-- A recorded source reads as a polynomial in every lane, within `[0, 2^61 + 128 n]`. -/
def cellOK (Z B9 n : Nat) (S : SymTerm) : Bool :=
  (List.range 128).all (fun t => match pev (CZ Z B9 t) S with
    | some p => decide (0 ≤ (ival (BdZ Z B9) p).1) && decide ((ival (BdZ Z B9) p).2 ≤ Hc + 128 * n) &&
        allDvd 16 p && (inAT (BdZ Z B9) p n || inBT (BdZ Z B9) p n)
    | none => false) && shapeOK S n

def cpaCellOK (Z B9 : Nat) : Bool := TL.cpa.all fun e => cellOK Z B9 e.1.2 e.2.2.1

/-- The occurrence bound the invariant holds below. -/
def Nmx : Nat := 2 ^ 40

/-- The copy table invariant at occurrence `n`. -/
def cpaInv (Z B9 n : Nat) (e : SymTerm × SymTerm × Int) : Prop :=
  n ≤ Nmx → (∀ t < 128, ∀ a, InB (BdZ Z B9) a → ∃ v, e.2.1.eval (ceG t a) = some v ∧ 0 ≤ v ∧ v ≤ Hc + 128 * n ∧ v % 16 = 0 ∧ inABv a v n) ∧
    shapeOK e.2.1 n = true ∧ e.2.1.mentions isWarpV = false

/-- `extE_inv` with the occurrence. -/
theorem extE_invN {α : Type} {base : List ((Nat × Nat) × α)} {sh : α → Option α} {N s : Nat}
    {P : Nat → α → Prop}
    (hb : ∀ n v, base.lookup (s, n) = some v → P n v) (hs : ∀ n v v', P n v → sh v = some v' → P (n + 3) v') :
    ∀ n v, extE base sh N s n = some v → P n v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v h
    rw [extE] at h
    split at h
    · exact hb n v h
    · split at h
      · cases h
      · cases hx : extE base sh N s (n - 3) with
        | none => rw [hx] at h; cases h
        | some w =>
          rw [hx, Option.bind_some] at h
          have := hs _ w v (ih (n - 3) (by omega) w hx) h
          rwa [show n - 3 + 3 = n by omega] at this

theorem genTab_invN {α : Type} {base : List ((Nat × Nat) × α)} {sh : α → Option α} {N M : Nat}
    {sites : List Nat} {P : Nat → α → Prop}
    (hb : ∀ s n v, base.lookup (s, n) = some v → P n v) (hs : ∀ n v v', P n v → sh v = some v' → P (n + 3) v')
    {s n : Nat} {v : α} (h : (genTab base sh N sites M).lookup (s, n) = some v) : P n v := by
  unfold genTab at h
  rcases hl : base.lookup (s, n) with _ | w
  · rw [Sol.TcAnyS.lookup_append_none hl] at h
    have hm := Sol.TcAnyS.lookup_mem' h
    simp only [List.mem_flatMap, List.mem_range'] at hm
    obtain ⟨b, -, hb'⟩ := hm
    simp only [genRow, List.mem_filterMap, Option.map_eq_some_iff] at hb'
    obtain ⟨s', -, w, hw, he⟩ := hb'
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨h1, h2⟩, h3⟩ := he
    subst h1 h2 h3
    exact extE_invN (fun n v h => hb s' n v h) hs _ _ hw
  · rw [Sol.TcAnyS.lookup_append_some hl] at h
    cases h
    exact hb s n _ hl

/-- The check on entries `a` to `a + w - 1`. -/
def cpaCellOKr (Z B9 a w : Nat) : Bool := ((TL.cpa.drop a).take w).all fun e => cellOK Z B9 e.1.2 e.2.2.1

theorem split8 {α : Type} (f : α → Bool) (l : List α) (hl : l.length = 128)
    (h : ∀ a < 8, ((l.drop (16 * a)).take 16).all f = true) : l.all f = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := List.all_eq_true.mp (h (i / 16) (by omega)) (l[i])
    (List.mem_iff_getElem.mpr ⟨i % 16, by simp; omega, by simp; congr 1; omega⟩)
  exact this

theorem cpaCellOK_of (Z B9 : Nat) (h : ∀ a < 8, cpaCellOKr Z B9 (16 * a) 16 = true) (hl : TL.cpa.length = 128) :
    cpaCellOK Z B9 = true :=
  split8 _ _ hl h

theorem cpa_len : TL.cpa.length = 128 := by decide +kernel

/-- The base entries satisfy the invariant. -/
theorem cpaInv_base {Z B9 : Nat} (hok : cpaCellOK Z B9 = true) {s n : Nat} {e : SymTerm × SymTerm × Int}
    (h : TL.cpa.lookup (s, n) = some e) (hw : e.2.1.mentions isWarpV = false) : cpaInv Z B9 n e := by
  intro _
  have hm := Sol.TcAnyS.lookup_mem' h
  have hc := List.all_eq_true.mp hok _ hm
  simp only [cellOK, Bool.and_eq_true] at hc
  refine ⟨fun t ht a ha => ?_, hc.2, hw⟩
  have hl := List.all_eq_true.mp hc.1 t (List.mem_range.mpr ht)
  rcases hp : pev (CZ Z B9 t) e.2.1 with _ | p <;> rw [hp] at hl
  · cases hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨hl, hl3⟩, hl4⟩ := hl
  replace hl := And.intro hl (And.intro hl3 hl4)
  have hg : Good (CZ Z B9 t) (ceG t a) a := ⟨ha, fun v q hv => by simp only [CZ] at hv; simp [ceG, hv]⟩
  have hev := pev_sound hg _ hp
  have hb := ival_sound ha p
  have hd := eval_divBy a hl.2.1
  refine ⟨_, hev, by omega, by omega, by rw [hd]; simp, ?_⟩
  simp only [inAT, inBT, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
  rcases hl.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have b1 := (ival_sound ha (sub p (scale 16 (atom 4)))).1
    have b2 := (ival_sound ha (sub endA (add p (add (scale 128 (atom 9)) (const (16 - 128 * (n : Int))))))).1
    simp only [eval_sub, eval_add, eval_scale, eval_atom, eval_const] at b1 b2
    left; constructor <;> omega
  · have b1 := (ival_sound ha (sub p (scale 16 (atom 5)))).1
    have b2 := (ival_sound ha (sub endB (add p (add (scale 128 (atom 9)) (const (16 - 128 * (n : Int))))))).1
    simp only [eval_sub, eval_add, eval_scale, eval_atom, eval_const] at b1 b2
    right; constructor <;> omega

theorem read64 {t : ITy} (hw : t.width = .w64) {z : Int} (h0 : 0 ≤ z) (h1 : z < 2 ^ 63) : t.read z = z := by
  unfold ITy.read toSigned
  rw [hw]
  split
  · split
    · simp only [Width.bits] at *; omega
    · rfl
  · rfl

theorem eval_add64 {env : Var → Option ℤ} {t : ITy} (hw : t.width = .w64) {X : SymTerm} {c : Int}
    (h0 : 0 ≤ c) (h1 : c < 2 ^ 63) {v : Int}
    (h : (SymTerm.app2 (.ibin .add t) X (.const c)).eval env = some v) :
    ∃ x, X.eval env = some x ∧ (t.read x + c) % 2 ^ 64 = v := by
  simp only [SymTerm.eval] at h
  rcases hx : X.eval env with _ | x <;> rw [hx] at h
  · cases h
  simp only [bind, Option.bind, Fn2.eval, IBin.eval, Option.map_some, Option.some.injEq, hw,
    Width.bits] at h
  rw [read64 hw h0 h1] at h
  exact ⟨x, rfl, h⟩

/-- The trip shift keeps the invariant, three occurrences on. -/
theorem cpaInv_shift {Z B9 n : Nat} {v v' : SymTerm × SymTerm × Int} (hv : cpaInv Z B9 n v)
    (hs : cpaSh v = some v') : cpaInv Z B9 (n + 3) v' := by
  intro hn3
  obtain ⟨hA, hsh, hw⟩ := hv (by omega)
  obtain ⟨D, S, z⟩ := v
  simp only [cpaSh] at hs
  cases hS : shiftS S with
  | none => rw [hS] at hs; cases hs
  | some S' =>
    rw [hS] at hs
    simp only [Option.map_some, Option.some.injEq] at hs
    subst hs
    unfold shiftS at hS
    split at hS
    · rename_i t X c
      simp only [Option.some.injEq] at hS
      subst hS
      simp only [SymTerm.mentions, Bool.or_eq_false_iff] at hw
      have hX : rn (ρL 768) X = X := rn_noWarp (ρL_noWarp 768) hw.1
      simp only [shapeOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsh
      obtain ⟨⟨⟨htw, hc0⟩, hc1⟩, hc16⟩ := hsh
      have hN : (n : Int) ≤ Nmx := by exact_mod_cast (show n ≤ Nmx by omega)
      simp only [Nmx, Hc] at hN hc1
      push_cast at hN
      refine ⟨fun t' ht' a ha => ?_, ?_, ?_⟩
      · obtain ⟨v0, hv0, hv00, hv01, hv16, hab⟩ := hA t' ht' a ha
        obtain ⟨x, hx, hxv⟩ := eval_add64 htw hc0 (by omega) hv0
        refine ⟨v0 + 384, ?_, by omega, by simp only [Hc] at hv01 ⊢; push_cast; omega, by omega, ?_⟩
        swap
        · unfold inABv at hab ⊢; push_cast; omega
        simp only [SymTerm.eval, hX, hx, bind, Option.bind, Fn2.eval, IBin.eval, Option.map_some, htw, Width.bits,
          Option.some.injEq]
        rw [read64 htw (by omega : (0 : Int) ≤ c + 384) (by omega)]
        rw [show t.read x + (c + 384) = (t.read x + c) + 384 by ring, Int.add_emod, hxv]
        rw [show (384 : Int) % 2 ^ 64 = 384 by norm_num]
        simp only [Hc] at hv01
        exact Int.emod_eq_of_lt (by omega) (by omega)
      · simp only [shapeOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htw, true_and]
        simp only [Hc]; push_cast; omega
      · simp only [SymTerm.mentions, hX, hw.1, Bool.or_false]
    · cases hS

/-- Every entry of the extended copy table satisfies the invariant. -/
theorem cpaInvX {Z B9 M : Nat} (hok : cpaCellOK Z B9 = true) {s n : Nat} {e : SymTerm × SymTerm × Int}
    (h : (TLx M).cpa.lookup (s, n) = some e) : cpaInv Z B9 n e :=
  genTab_invN (P := cpaInv Z B9) (fun s n v hl => cpaInv_base hok hl (by
      have hb := List.all_eq_true.mp cpaBaseOK_ok _ (Sol.TcAnyS.lookup_mem' hl)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
      exact hb.1.2))
    (fun n v v' hv hs => cpaInv_shift hv hs) h

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

section
variable {L : Launch 𝕜} {T pA pB pC Z B9 : Nat} (hF : LaunchT L T pA pB pC) (hz : L.nctaid.z ≤ Z)
  (h9 : T - 3 ≤ B9)
include hF hz h9

/-- The CTA's symbols are in the launch box. -/
theorem inB_box (c : Fin L.nctaid.size) : InB (BdZ Z B9) (aOfT L T c) := by
  have hb := inB_okT hF c
  obtain ⟨-, -, hzc⟩ := dim3_pos_lt c.isLt
  have hT3 := hF.T3
  intro j
  have hj := hb j
  by_cases h78 : j = 7 ∨ j = 8
  · rcases h78 with rfl | rfl
    · simp only [BdZ, aOfT] at hj ⊢; simp; omega
    · simp only [BdZ, aOfT] at hj ⊢; simp; omega
  · by_cases hj9 : j = 9
    · subst hj9; simp only [BdZ, aOfT]; simp; omega
    · simp only [BdZ, if_neg h78, if_neg hj9]; exact hj

/-- A copy's source and cells, valued in thread `i`: the source `v`, the cells `v + 2 j`. -/
theorem cell_valT (hok : cpaCellOK Z B9 = true) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (M T0 m : Nat)
    (i : Fin 128) {s n : Nat} {D S : SymTerm} {z : Int} (h : (TLx M).cpa.lookup (s, n) = some (D, S, z))
    (hn : n ≤ Nmx) :
    ∃ v : ℤ, S.evalVal (envT L M₀ c M T T0 m i) M₀ = some (.int v) ∧ 0 ≤ v ∧ v ≤ Hc + 128 * n ∧ v % 16 = 0 ∧
      inABv (aOfT L T c) v n ∧ ∀ j < 8, (vecCellTerm S ⟨.b, .w16⟩ j).evalVal (envT L M₀ c M T T0 m i) M₀ = some (.int (v + 2 * j)) := by
  obtain ⟨hA, -, -⟩ := cpaInvX hok h hn
  obtain ⟨v, hev, h0, h1, h16, hab⟩ := hA i i.isLt (aOfT L T c) (inB_box hF hz h9 c)
  have hce := conc_okT hF M₀ c M T0 m i
  refine ⟨v, evalV_of hce hev, h0, h1, h16, hab, fun j hj => ?_⟩
  apply evalV_of hce
  unfold vecCellTerm
  split
  · rename_i hj0
    rw [hj0]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    exact hev
  · have hr : ∀ z : Int, (⟨.b, .w64⟩ : ITy).read z = z := fun z => by simp [ITy.read]
    rw [SymTerm.eval_mk2_of_not_pbin _ (by intro op h; cases h)]
    simp only [SymTerm.eval, hev, bind, Option.bind, Fn2.eval, IBin.eval, Option.map_some, hr,
      Width.bits, Width.bytes, Option.some.injEq]
    simp only [Hc, Nmx] at h1 hn
    have : (n : Int) ≤ 2 ^ 40 := by exact_mod_cast hn
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    push_cast; ring

end

end Sol.TcAnyM.ThreadM
