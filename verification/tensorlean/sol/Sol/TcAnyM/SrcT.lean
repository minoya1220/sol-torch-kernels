import Sol.TcAnyM.CellT

/-! # The copies' exact sources

Each recorded copy source at site `s`, occurrence `n`, reads in lane `t` as the polynomial
`Q t s + 128 n` (`srcCellOK`, checked by the kernel per box in `SR/`); the trip shift adds `384`, so
every entry of the extended table does (`srcInvX`). -/

namespace Sol.TcAnyM.ThreadM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.GridBridge
open Sol.TcAny Sol.TcAnyS Sol.TcKS.GemmRunG Sol.Tc.SymTc Sol.Tc.Poly

/-- The copy sites. -/
def cpSites : List Nat := (TL.cpa.map (·.1.1)).eraseDups

/-- The first recorded occurrence of each site. -/
def firstN (s : Nat) : Nat := ((TL.cpa.find? fun e => e.1.1 == s).map (·.1.2)).getD 0

-- Each site's source in lane `t`, less `128 n`.
set_option maxRecDepth 100000 in
#lit Qtab : List (List Poly) := cpSites.map fun s => (List.range 128).map fun t =>
  match TL.cpa.lookup (s, firstN s) with
  | some (_, S, _) => match pev (CZ 2 1000 t) S with
    | some p => sub p (const (128 * (firstN s : Int)))
    | none => []
  | none => []

/-- Site `s`'s source in lane `t`, less `128 n`. -/
def Qof (t s : Nat) : Poly := (Qtab.getD (cpSites.idxOf s) []).getD t []

/-- The exact check on entries `a` to `a + w - 1`. -/
def srcCellOK (Z B9 a w : Nat) : Bool := ((TL.cpa.drop a).take w).all fun e =>
  (List.range 128).all fun t => match pev (CZ Z B9 t) e.2.2.1 with
    | some p => sub p (add (Qof t e.1.1) (const (128 * (e.1.2 : Int)))) == []
    | none => false

theorem split16 {α : Type} (f : α → Bool) (l : List α) (hl : l.length = 128)
    (h : ∀ a < 16, ((l.drop (8 * a)).take 8).all f = true) : l.all f = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact List.all_eq_true.mp (h (i / 8) (by omega)) (l[i])
    (List.mem_iff_getElem.mpr ⟨i % 8, by simp; omega, by simp; congr 1; omega⟩)

/-- The whole table's exact check. -/
def srcOK (Z B9 : Nat) : Bool := TL.cpa.all fun e =>
  (List.range 128).all fun t => match pev (CZ Z B9 t) e.2.2.1 with
    | some p => sub p (add (Qof t e.1.1) (const (128 * (e.1.2 : Int)))) == []
    | none => false

theorem srcOK_of {Z B9 : Nat} (h : ∀ a < 16, srcCellOK Z B9 (8 * a) 8 = true) : srcOK Z B9 = true :=
  split16 _ _ cpa_len h

theorem eval_sub_nil {a : Nat → Int} {p q : Poly} (h : sub p q = []) : eval a p = eval a q := by
  have := congrArg (eval a) h
  rw [eval_sub, eval_nil] at this
  omega

/-- The exact invariant at site `s`, occurrence `n`. -/
def srcInv (Z B9 s n : Nat) (e : SymTerm × SymTerm × Int) : Prop :=
  ∀ t < 128, ∀ a, InB (BdZ Z B9) a → e.2.1.eval (ceG t a) = some (eval a (Qof t s) + 128 * n)

theorem srcInv_base {Z B9 : Nat} (hok : srcOK Z B9 = true) {s n : Nat} {e : SymTerm × SymTerm × Int}
    (h : TL.cpa.lookup (s, n) = some e) : srcInv Z B9 s n e := by
  intro t ht a ha
  have hm := Sol.TcAnyS.lookup_mem' h
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hok _ hm) t (List.mem_range.mpr ht)
  simp only at hc
  rcases hp : pev (CZ Z B9 t) e.2.1 with _ | p <;> rw [hp] at hc
  · cases hc
  simp only [beq_iff_eq] at hc
  have hg : Good (CZ Z B9 t) (ceG t a) a := ⟨ha, fun v q hv => by simp only [CZ] at hv; simp [ceG, hv]⟩
  rw [pev_sound hg _ hp, eval_sub_nil hc, eval_add, eval_const]

/-- The trip shift adds `384` to a source the copy invariant holds for. -/
theorem cpaSh_eval {Z B9 n : Nat} {v v' : SymTerm × SymTerm × Int} (hv : cpaInv Z B9 n v) (hn : n + 3 ≤ Nmx)
    (hs : cpaSh v = some v') {t : Nat} (ht : t < 128) {a : Nat → Int} (ha : InB (BdZ Z B9) a) {x : Int}
    (hx0 : v.2.1.eval (ceG t a) = some x) : v'.2.1.eval (ceG t a) = some (x + 384) := by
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
    · rename_i ty X c
      simp only [Option.some.injEq] at hS
      subst hS
      simp only [SymTerm.mentions, Bool.or_eq_false_iff] at hw
      have hX : rn (ρL 768) X = X := rn_noWarp (ρL_noWarp 768) hw.1
      simp only [shapeOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsh
      obtain ⟨⟨⟨htw, hc0⟩, hc1⟩, hc16⟩ := hsh
      have hN : (n : Int) ≤ Nmx := by exact_mod_cast (show n ≤ Nmx by omega)
      simp only [Nmx, Hc] at hN hc1
      push_cast at hN
      obtain ⟨v0, hv0, hv00, hv01, -, -⟩ := hA t ht a ha
      simp only at hx0 hv0
      rw [hx0] at hv0
      cases hv0
      obtain ⟨y, hy, hyv⟩ := eval_add64 htw hc0 (by omega) hx0
      simp only [SymTerm.eval, hX, hy, bind, Option.bind, Fn2.eval, IBin.eval, Option.map_some, htw, Width.bits,
        Option.some.injEq]
      rw [read64 htw (by omega : (0 : Int) ≤ c + 384) (by omega)]
      rw [show ty.read y + (c + 384) = (ty.read y + c) + 384 by ring, Int.add_emod, hyv]
      rw [show (384 : Int) % 2 ^ 64 = 384 by norm_num]
      simp only [Hc] at hv01
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · cases hS

/-- `genTab_invN` with the site. -/
theorem genTab_invS {α : Type} {base : List ((Nat × Nat) × α)} {sh : α → Option α} {N M : Nat}
    {sites : List Nat} {P : Nat → Nat → α → Prop}
    (hb : ∀ s n v, base.lookup (s, n) = some v → P s n v) (hs : ∀ s n v v', P s n v → sh v = some v' → P s (n + 3) v')
    {s n : Nat} {v : α} (h : (genTab base sh N sites M).lookup (s, n) = some v) : P s n v := by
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
    exact extE_invN (P := P s') (fun n v h => hb s' n v h) (fun n v v' => hs s' n v v') _ _ hw
  · rw [Sol.TcAnyS.lookup_append_some hl] at h
    cases h
    exact hb s n _ hl

/-- **Every entry of the extended copy table reads as `Q t s + 128 n`.** -/
theorem srcInvX {Z B9 M : Nat} (hok : cpaCellOK Z B9 = true) (hsok : srcOK Z B9 = true) {s n : Nat}
    {e : SymTerm × SymTerm × Int} (h : (TLx M).cpa.lookup (s, n) = some e) (hn : n ≤ Nmx) :
    srcInv Z B9 s n e := by
  have key : ∀ s n e, (TLx M).cpa.lookup (s, n) = some e →
      (n ≤ Nmx → srcInv Z B9 s n e) ∧ cpaInv Z B9 n e := by
    intro s n e h
    refine genTab_invS (P := fun s n e => (n ≤ Nmx → srcInv Z B9 s n e) ∧ cpaInv Z B9 n e) ?_ ?_ h
    · intro s n v hl
      refine ⟨fun _ => srcInv_base hsok hl, cpaInvX (M := 0) (s := s) hok ?_⟩
      unfold TLx genTab
      exact Sol.TcAnyS.lookup_append_some hl
    · intro s n v v' ⟨h1, h2⟩ hs
      refine ⟨fun hn3 t ht a ha => ?_, cpaInv_shift h2 hs⟩
      rw [cpaSh_eval h2 hn3 hs ht ha (h1 (by omega) t ht a ha)]
      push_cast; ring_nf
  exact (key s n e h).1 hn

end Sol.TcAnyM.ThreadM
