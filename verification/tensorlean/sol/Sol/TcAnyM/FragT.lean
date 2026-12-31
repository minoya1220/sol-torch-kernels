import Sol.TcAnyM.MmaDataT

/-! # The `mma` operands for `T` tiles: their keys and layout

Each `mma` at site `s`, occurrence `n`, takes its A operands from the `ldmatrix` at one site and
occurrence, its B operands from another, at register offset `0` or `2` (`OpK`); the read tile is the
`mma`'s occurrence `n` (`opInvX`). Each `ldmatrix` lane `32 w + u` reads row `RowT s (32 w) + ro u`,
column `ColT s (32 w) + co u` of its tile (`layoutOK`). -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG

/-! ## The `ldmatrix` lanes' layout -/

/-- Lane `t`'s row of the tile at `ldmatrix` site `s`, and its first column. -/
def RowT (s t : Nat) : Nat := 16 * ((ldOC s t).2 % 4) + (ldOC s t).1 / 8
def ColT (s t : Nat) : Nat := 8 * ((ldOC s t).1 % 8)
/-- Whether site `s` reads A. -/
def IsAs (s : Nat) : Bool := decide ((ldOC s 0).2 < 4)

def roA (u : Nat) : Nat := u % 16
def coA (u : Nat) : Nat := 8 * (u / 16)
def roB (u : Nat) : Nat := u % 8 + 16 * (u / 16)
def coB (u : Nat) : Nat := 8 * (u % 16 / 8)

def layoutOK : Bool := ldSites.all fun s => (List.range 4).all fun w => (List.range 32).all fun u =>
  decide ((ldOC s (32 * w + u)).2 < 4 ↔ IsAs s = true) &&
  (if IsAs s then RowT s (32 * w + u) == RowT s (32 * w) + roA u && ColT s (32 * w + u) == ColT s (32 * w) + coA u
   else RowT s (32 * w + u) == RowT s (32 * w) + roB u && ColT s (32 * w + u) == ColT s (32 * w) + coB u)

set_option maxRecDepth 100000 in
theorem layoutOK_ok : layoutOK = true := by decide +kernel

theorem layout_at {s w u : Nat} (hs : s ∈ ldSites) (hw : w < 4) (hu : u < 32) :
    ((ldOC s (32 * w + u)).2 < 4 ↔ IsAs s = true) ∧
    (IsAs s = true → RowT s (32 * w + u) = RowT s (32 * w) + roA u ∧ ColT s (32 * w + u) = ColT s (32 * w) + coA u) ∧
    (IsAs s = false → RowT s (32 * w + u) = RowT s (32 * w) + roB u ∧ ColT s (32 * w + u) = ColT s (32 * w) + coB u) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp layoutOK_ok s hs) w
    (List.mem_range.mpr hw)) u (List.mem_range.mpr hu)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun ha => ?_, fun hb => ?_⟩
  · rw [ha, if_pos rfl] at h2; simpa using h2
  · rw [hb] at h2; simpa using h2

/-! ## The operand keys -/

/-- The variable an operand term reads (the high one of a pair when `hi`). -/
def chosenT (t : SymTerm) : Option Var := (selVarT t).map fun (x, y, hi) => if hi then y else x

/-- An `mma`'s operand keys: A's site and occurrence, B's, B's first register. -/
structure OpK where
  sa : Nat
  na : Nat
  sb : Nat
  nb : Nat
  bo : Nat
deriving DecidableEq

def opKeysT (As Bs : List SymTerm) : Option OpK :=
  match As[0]?.bind chosenT, Bs[0]?.bind chosenT with
  | some (.warpValue sa p _), some (.warpValue sb q _) => some ⟨sa, p / 256, sb, q / 256, q / 16 % 16⟩
  | _, _ => none

/-- The prefetching `ldmatrix` sites (they read the next trip's tile). -/
def pref (s : Nat) : Nat := if s = 614 ∨ s = 615 ∨ s = 619 ∨ s = 620 then 1 else 0

/-- The `mma` site's k-chunk class within a tile. -/
def clsOf (s : Nat) : Nat := ColT ((((TL.mma.lookup (s, 1)).bind fun x => opKeysT x.1 x.2.1).map (·.sa)).getD 0) 0 / 16

/-- A row of the `mma` site's A block for warp `w`, of its B block, and B's register offset. -/
def RAs (s w : Nat) : Nat := RowT ((((TL.mma.lookup (s, 1)).bind fun x => opKeysT x.1 x.2.1).map (·.sa)).getD 0) (32 * w)
def RBs (s w : Nat) : Nat := RowT ((((TL.mma.lookup (s, 1)).bind fun x => opKeysT x.1 x.2.1).map (·.sb)).getD 0) (32 * w)
def boS (s : Nat) : Nat := ((((TL.mma.lookup (s, 1)).bind fun x => opKeysT x.1 x.2.1).map (·.bo)).getD 0)

/-- An entry's operand description at occurrence `n`. -/
def opDescB (s n : Nat) (As Bs : List SymTerm) (k : OpK) : Bool :=
  (List.range 4).all (fun j => (As[j]?.bind chosenT) == some (tcVar k.sa 4 j k.na)) &&
  (List.range 2).all (fun j => (Bs[j]?.bind chosenT) == some (tcVar k.sb 4 (k.bo + j) k.nb)) &&
  (k.bo == 0 || k.bo == 2) && ldSites.contains k.sa && ldSites.contains k.sb && IsAs k.sa && !IsAs k.sb &&
  (k.na + pref k.sa == n) && (k.nb + pref k.sb == n) && (!(1 ≤ n) || (decide (399 ≤ k.sa) && decide (399 ≤ k.sb))) &&
  (k.bo == boS s) && (List.range 4).all (fun w => RowT k.sa (32 * w) == RAs s w && RowT k.sb (32 * w) == RBs s w &&
    ColT k.sa (32 * w) == 16 * clsOf s && ColT k.sb (32 * w) == 16 * clsOf s) && decide (clsOf s < 4)

def opBaseOK : Bool := TL.mma.all fun e => match opKeysT e.2.1 e.2.2.1 with
  | some k => opDescB e.1.1 e.1.2 e.2.1 e.2.2.1 k
  | none => false

set_option maxRecDepth 100000 in
theorem opBaseOK_ok : opBaseOK = true := by decide +kernel


/-! ## The extended table keeps the description -/

/-- The description, holding for some keys. -/
def OpInv (s n : Nat) (e : List SymTerm × List SymTerm × List SymTerm) : Prop :=
  ∃ k, opKeysT e.1 e.2.1 = some k ∧ opDescB s n e.1 e.2.1 k = true

theorem chosen_rn (ρ : Var → Var) {t : SymTerm} {v : Var} (h : chosenT t = some v) : chosenT (rn ρ t) = some (ρ v) := by
  unfold chosenT at h ⊢
  rcases hs : selVarT t with _ | ⟨x, y, hi⟩
  · rw [hs] at h; cases h
  · rw [hs] at h
    rw [selVarT_rn hs]
    simp only [Option.map_some, Option.some.injEq] at h ⊢
    rw [← h]; cases hi <;> rfl

theorem getbind_map (ρ : Var → Var) (L : List SymTerm) (j : Nat) {v : Var} (h : L[j]?.bind chosenT = some v) :
    (L.map (rn ρ))[j]?.bind chosenT = some (ρ v) := by
  rcases ht : L[j]? with _ | t
  · rw [ht] at h; cases h
  · rw [ht, Option.bind_some] at h
    rw [List.getElem?_map, ht, Option.map_some, Option.bind_some, chosen_rn ρ h]

theorem ρL_tcVar {s j n : Nat} (hs : 399 ≤ s) (hj : j < 16) : ρL 768 (tcVar s 4 j n) = tcVar s 4 j (n + 3) := by
  have hm : movedW s (4 + 16 * j + 256 * n) := ⟨hs, by omega⟩
  simp only [tcVar, ρL, if_pos hm]
  rw [show 4 + 16 * j + 256 * n + 768 = 4 + 16 * j + 256 * (n + 3) by ring]

theorem opDesc_shift {s n : Nat} {As Bs : List SymTerm} {k : OpK} (hk : opKeysT As Bs = some k)
    (h : opDescB s n As Bs k = true) (hn : 1 ≤ n) :
    opKeysT (As.map (rn (ρL 768))) (Bs.map (rn (ρL 768))) = some ⟨k.sa, k.na + 3, k.sb, k.nb + 3, k.bo⟩ ∧
    opDescB s (n + 3) (As.map (rn (ρL 768))) (Bs.map (rn (ρL 768))) ⟨k.sa, k.na + 3, k.sb, k.nb + 3, k.bo⟩ = true := by
  simp only [opDescB, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA, hB⟩, hbo⟩, hsa⟩, hsb⟩, hia⟩, hib⟩, hna⟩, hnb⟩, hge⟩, hbs⟩, hrow⟩, hcl⟩ := h
  have hge' : 399 ≤ k.sa ∧ 399 ≤ k.sb := by
    rcases hge with h | h
    · simp at h; omega
    · exact h
  have hA' : ∀ j < 4, (As.map (rn (ρL 768)))[j]?.bind chosenT = some (tcVar k.sa 4 j (k.na + 3)) := by
    intro j hj
    rw [getbind_map _ As j (hA j hj), ρL_tcVar hge'.1 (by omega)]
  have hbo4 : k.bo ≤ 2 := by rcases hbo with h | h <;> omega
  have hB' : ∀ j < 2, (Bs.map (rn (ρL 768)))[j]?.bind chosenT = some (tcVar k.sb 4 (k.bo + j) (k.nb + 3)) := by
    intro j hj
    rw [getbind_map _ Bs j (hB j hj), ρL_tcVar hge'.2 (by omega)]
  refine ⟨?_, ?_⟩
  · unfold opKeysT
    rw [hA' 0 (by omega), hB' 0 (by omega)]
    simp only [tcVar, Option.some.injEq, OpK.mk.injEq]
    refine ⟨trivial, by omega, trivial, by omega, by omega⟩
  · simp only [opDescB, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, Bool.or_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', List.contains_iff_mem]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA', hB'⟩, hbo⟩, hsa⟩, hsb⟩, hia⟩, hib⟩, by omega⟩, by omega⟩, Or.inr hge'⟩, hbs⟩, hrow⟩, hcl⟩

/-- `extE_invN`, the shift needed only from occurrence `N - 3` on. -/
theorem extE_invLo {α : Type} {base : List ((Nat × Nat) × α)} {sh : α → Option α} {N s : Nat}
    {P : Nat → α → Prop}
    (hb : ∀ n v, base.lookup (s, n) = some v → P n v)
    (hs : ∀ n v v', N ≤ n + 3 → P n v → sh v = some v' → P (n + 3) v') :
    ∀ n v, extE base sh N s n = some v → P n v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v h
    rw [extE] at h
    split at h
    · exact hb n v h
    · rename_i hnN
      split at h
      · cases h
      · cases hx : extE base sh N s (n - 3) with
        | none => rw [hx] at h; cases h
        | some w =>
          rw [hx, Option.bind_some] at h
          have := hs _ w v (by omega) (ih (n - 3) (by omega) w hx) h
          rwa [show n - 3 + 3 = n by omega] at this

theorem genTab_invLo {α : Type} {base : List ((Nat × Nat) × α)} {sh : α → Option α} {N M : Nat}
    {sites : List Nat} {P : Nat → Nat → α → Prop}
    (hb : ∀ s n v, base.lookup (s, n) = some v → P s n v)
    (hs : ∀ s n v v', N ≤ n + 3 → P s n v → sh v = some v' → P s (n + 3) v')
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
    exact extE_invLo (P := P s') (fun n v h => hb s' n v h) (fun n v v' => hs s' n v v') _ _ hw
  · rw [Sol.TcAnyS.lookup_append_some hl] at h
    cases h
    exact hb s n _ hl

/-- **Every `mma` entry of the extended table has its operand description.** -/
theorem opInvX {M s n : Nat} {e : List SymTerm × List SymTerm × List SymTerm}
    (h : (TLx M).mma.lookup (s, n) = some e) : OpInv s n e := by
  refine genTab_invLo (P := OpInv) (fun s n v hl => ?_) (fun s n v v' hn hv hs => ?_) h
  · have hb := List.all_eq_true.mp opBaseOK_ok _ (Sol.TcAnyS.lookup_mem' hl)
    simp only at hb
    split at hb
    · rename_i k hk; exact ⟨k, hk, hb⟩
    · cases hb
  · obtain ⟨k, hk, hd⟩ := hv
    obtain ⟨As, Bs, Cs⟩ := v
    simp only [mmaSh, Option.some.injEq] at hs
    subst hs
    obtain ⟨h1, h2⟩ := opDesc_shift hk hd (by omega)
    exact ⟨_, h1, h2⟩

end Sol.TcAnyM.ThreadM
