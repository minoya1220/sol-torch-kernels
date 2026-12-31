import Sol.TcK512.GemmGridE
import Sol.TcK512.GemmFragG

/-! # The GEMM's function on the edge launch: fragments as A and B elements

As `Sol.TcK512.GemmFragG`, with the CTA's tiles based at `pA + 2 · 512 · (64 cx + M cz)` and
`pB + 2 · 512 · (64 cy + N cz)`: each `mma` fragment element is a global bf16 cell of A or B where
its row is inside the matrix (`64 cx + r < M`, `64 cy + r < N`), and 0 past it; each `mma` product
is the sum, over its 16-column k-chunk, of A's row against B's row, so masked. The copies' sources
by tile and offset are the full-tile launch's (`srcTOK`), and each copy's row test compares its
tile row with `M` or `N` (`rtOK`). -/

namespace Sol.TcK512.GemmFragE
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.TcK512.GemmRunE Sol.TcK512.GemmAddrE Sol.TcK512.GemmEnvE
open Sol.TcK512.GemmInvG (cpaPos)
open Sol.TcK512.GemmAddrG (ldEnt ldmPosL keyAt ldmLOK_ok)
open Sol.TcK512.GemmPosE
open Sol.TcK512.GemmFragG (cpaKeyOK cpaKeyOK_ok rowLoc rowOK rowOK_ok ldI chosen chunk opKeys
  roA coA roB coB isAPlace rowLoc_flag ldIdx_eq op_info laneOf_val a_arith b_arith foldl_congr' keysOf RAf RBf boF)
open Sol.TcK512.GemmEnvG (ldEnt_lt opTerm laneOf realOf tcVar_p ldIdx selVar_eval ofVal_zero)
open Sol.TcK512.GemmAddrG (rowOp selVar isRow isZero)
open PtxSem.Symbolic.Reconstruct.TermEquiv
open Sol.Tc.Poly (Poly pev ival eval InB allDvd sub add scale mul atom const asConst)

/-- The A tile's base for the CTA (`pA + 2 · 512 · (64 cx + M cz)`) and the B tile's. -/
def baseAP : Poly := add (scale 16 (atom 4)) (add (scale 65536 (atom 0)) (scale 1024 (mul mP (atom 7))))
def baseBP : Poly := add (scale 16 (atom 5)) (add (scale 65536 (atom 1)) (scale 1024 (mul nP (atom 7))))
def aBase (a : Nat → Int) : Nat := (eval a baseAP).toNat
def bBase (a : Nat → Int) : Nat := (eval a baseBP).toNat

/-- A copy source by tile and offset. -/
def locOf (p : Poly) : Bool × Nat :=
  match asConst (sub p baseAP) with
  | some o => (true, o.toNat)
  | none => match asConst (sub p baseBP) with
    | some o => (false, o.toNat)
    | none => (true, 0)

/-- `srcP` by the recorded key. -/
def srcPK (t i : Nat) : Poly :=
  match cpaSL.lookup (cpaKeyL.getD i (0, 0)) with | some (_, S, _) => (pev (CT t) S).getD [] | none => []

/-- The row comparison by the recorded key. -/
def cmpK (t i : Nat) : Option (Poly × Poly) :=
  match cpaSL.lookup (cpaKeyL.getD i (0, 0)) with
  | some (_, _, P) => (jOf P).bind fun j => ((qsOf P)[j]?).bind (rowCmp t)
  | none => none

theorem key_eq {i : Nat} (hi : i < 64) :
    cpaKeyL.getD i (0, 0) = ((tabAt 0 (cpaPos.getD i 0)).1.1 - 1, (tabAt 0 (cpaPos.getD i 0)).1.2) := by
  have h := List.all_eq_true.mp cpaKeyOK_ok i (List.mem_range.mpr hi)
  simp only [beq_iff_eq] at h
  rw [h, keyAt, Sol.TcK512.GemmBridgeE.tabAt_eq (cpaPos_lt (Sol.TcK512.GemmEnvG.cpaPos_getD_mem hi))]

theorem srcPK_eq {t i : Nat} (hi : i < 64) : srcPK t i = srcP t (cpaPos.getD i 0) := by
  unfold srcPK srcP cpaAt; rw [key_eq hi]; rfl

theorem cmpK_eq {t i : Nat} (hi : i < 64) : cmpK t i = cpaCmp t (cpaPos.getD i 0) := by
  unfold cmpK cpaCmp cpaAt; rw [key_eq hi]; rfl

/-- The table (the full-tile launch's), and each source exactly its tile's base plus the offset. -/
def srcTOK : Bool := srcLT == ((List.range 128).map fun t => (List.range 64).map fun i => locOf (srcPK t i)) &&
  (List.range 128).all fun t => (List.range 64).all fun i =>
    let lo := locOf (srcPK t i)
    sub (srcPK t i) (add (if lo.1 then baseAP else baseBP) (const lo.2)) == []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem srcT_lit : srcLT = ((List.range 128).map fun t => (List.range 64).map fun i => locOf (srcPK t i)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem srcTOK_c0 : (List.range' 0 32).all (fun t => (List.range 64).all fun i =>
    let lo := locOf (srcPK t i)
    sub (srcPK t i) (add (if lo.1 then baseAP else baseBP) (const lo.2)) == []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem srcTOK_c1 : (List.range' 32 32).all (fun t => (List.range 64).all fun i =>
    let lo := locOf (srcPK t i)
    sub (srcPK t i) (add (if lo.1 then baseAP else baseBP) (const lo.2)) == []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem srcTOK_c2 : (List.range' 64 32).all (fun t => (List.range 64).all fun i =>
    let lo := locOf (srcPK t i)
    sub (srcPK t i) (add (if lo.1 then baseAP else baseBP) (const lo.2)) == []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem srcTOK_c3 : (List.range' 96 32).all (fun t => (List.range 64).all fun i =>
    let lo := locOf (srcPK t i)
    sub (srcPK t i) (add (if lo.1 then baseAP else baseBP) (const lo.2)) == []) = true := by decide +kernel

theorem srcTOK_ok : srcTOK = true := by
  unfold srcTOK
  rw [Bool.and_eq_true]
  refine ⟨beq_iff_eq.mpr srcT_lit, List.all_eq_true.mpr fun t ht => ?_⟩
  have ht' := List.mem_range.mp ht
  by_cases h0 : t < 32
  · exact List.all_eq_true.mp srcTOK_c0 t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : t < 64
  · exact List.all_eq_true.mp srcTOK_c1 t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : t < 96
  · exact List.all_eq_true.mp srcTOK_c2 t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp srcTOK_c3 t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)


/-- A copy's tile row (offset over 1024) against `M` (A) or `N` (B), its row test. -/
def rtOK : Bool := (List.range 128).all fun t => (List.range 64).all fun i =>
  let lo := (srcLT.getD t []).getD i (true, 0)
  cmpK t i == some (add (scale 64 (atom (if lo.1 then 0 else 1))) (const (lo.2 / 1024 : Nat)), if lo.1 then mP else nP)

set_option maxRecDepth 100000 in
theorem rtOK_c0 : (List.range' 0 32).all (fun t => (List.range 64).all fun i =>
  let lo := (srcLT.getD t []).getD i (true, 0)
  cmpK t i == some (add (scale 64 (atom (if lo.1 then 0 else 1))) (const (lo.2 / 1024 : Nat)), if lo.1 then mP else nP)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rtOK_c1 : (List.range' 32 32).all (fun t => (List.range 64).all fun i =>
  let lo := (srcLT.getD t []).getD i (true, 0)
  cmpK t i == some (add (scale 64 (atom (if lo.1 then 0 else 1))) (const (lo.2 / 1024 : Nat)), if lo.1 then mP else nP)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rtOK_c2 : (List.range' 64 32).all (fun t => (List.range 64).all fun i =>
  let lo := (srcLT.getD t []).getD i (true, 0)
  cmpK t i == some (add (scale 64 (atom (if lo.1 then 0 else 1))) (const (lo.2 / 1024 : Nat)), if lo.1 then mP else nP)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rtOK_c3 : (List.range' 96 32).all (fun t => (List.range 64).all fun i =>
  let lo := (srcLT.getD t []).getD i (true, 0)
  cmpK t i == some (add (scale 64 (atom (if lo.1 then 0 else 1))) (const (lo.2 / 1024 : Nat)), if lo.1 then mP else nP)) = true := by decide +kernel

theorem rtOK_ok : rtOK = true := by
  unfold rtOK
  refine List.all_eq_true.mpr fun t ht => ?_
  have ht' := List.mem_range.mp ht
  by_cases h0 : t < 32
  · exact List.all_eq_true.mp rtOK_c0 t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : t < 64
  · exact List.all_eq_true.mp rtOK_c1 t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : t < 96
  · exact List.all_eq_true.mp rtOK_c2 t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp rtOK_c3 t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)


theorem base_nonneg {a : Nat → Int} (ha : InB Bd a) : 0 ≤ eval a baseAP ∧ 0 ≤ eval a baseBP := by
  have h4 := (ha 4).1; have h5 := (ha 5).1; have h0 := (ha 0).1; have h1 := (ha 1).1
  have h2 := (ha 2).1; have h3 := (ha 3).1; have h7 := (ha 7).1; have h9 := (ha 9).1; have h10 := (ha 10).1
  simp only [baseAP, baseBP, mP, nP, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_atom,
    Sol.Tc.Poly.eval_mul, Sol.Tc.Poly.eval_const]
  constructor <;> positivity

/-- A copy's source: its tile's base plus the table's offset. -/
theorem srcT_eq {a : Nat → Int} (ha : InB Bd a) {t i : Nat} (ht : t < 128) (hi : i < 64) :
    (if ((srcLT.getD t []).getD i (true, 0)).1 then aBase a else bBase a) + ((srcLT.getD t []).getD i (true, 0)).2 =
      srcN a t (cpaPos.getD i 0) := by
  have hok := srcTOK_ok
  simp only [srcTOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨h, hall⟩ := hok
  have hz := hall t ht i hi
  have he := congrArg (eval a) hz
  rw [Sol.Tc.Poly.eval_sub, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_const, Sol.Tc.Poly.eval_nil] at he
  have hlo : (srcLT.getD t []).getD i (true, 0) = locOf (srcPK t i) := by
    simp only [h, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht,
      List.getElem?_range hi, Option.map_some, Option.getD_some]
  rw [hlo]
  obtain ⟨b1, b2⟩ := base_nonneg ha
  unfold srcN aBase bBase
  rw [← srcPK_eq hi]
  rcases hf : (locOf (srcPK t i)).1 <;> simp only [hf, if_true, if_false, Bool.false_eq_true] at he ⊢ <;> omega

/-- Whether a source's tile row is inside the matrix: `64 cx + row < M` (A) or `64 cy + row < N` (B). -/
def rowIn (a : Nat → Int) (lo : Bool × Nat) : Bool :=
  decide (64 * a (if lo.1 then 0 else 1) + (lo.2 / 1024 : Nat) < eval a (if lo.1 then mP else nP))

/-- A copy's source size: 16 exactly where its tile row is inside the matrix. -/
theorem szN_iff (a : Nat → Int) {t i : Nat} (ht : t < 128) (hi : i < 64) :
    szN a t (cpaPos.getD i 0) = 16 ↔ rowIn a ((srcLT.getD t []).getD i (true, 0)) = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp rtOK_ok t (List.mem_range.mpr ht)) i (List.mem_range.mpr hi)
  simp only [beq_iff_eq] at h
  unfold szN
  rw [← cmpK_eq hi, h]
  simp only [rowIn, decide_eq_true_eq]
  generalize (srcLT.getD t []).getD i (true, 0) = lo
  rcases lo with ⟨_ | _, o⟩ <;>
    simp [Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_atom, Sol.Tc.Poly.eval_const] <;>
    split_ifs <;> omega

/-! ## Fragment elements as global elements -/

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The real a bf16 cell of global memory holds (0 if none). -/
def bfR (M₀ : Mem 𝕜) (a : Nat) : 𝕜 := realOf (FP.ofVal .bf16 ((M₀.load a .w16).getD (.int 0)))

/-- Its global address. -/
def rowAddr (a : Nat → Int) (pi t : Nat) : Nat :=
  (if (rowLoc pi t).1 then aBase a else bBase a) + (rowLoc pi t).2

theorem rowAddr_eq (a : Nat → Int) {pi t : Nat} (hpi : pi < 132) (ht : t < 128) :
    rowAddr a pi t = (if isAPlace pi then aBase a else bBase a) + (rowLoc pi t).2 := by
  simp only [rowAddr, rowLoc_flag hpi ht]

theorem rowV_eq {a : Nat → Int} (ha : InB Bd a) (M₀ : Mem 𝕜) (pi w jj col : Nat) :
    rowV a M₀ pi w jj col = if rowIn a (rowLoc pi (w * 32 + jj)) then
      (M₀.load (rowAddr a pi (w * 32 + jj) + 2 * col) .w16).getD (.int 0) else .int 0 := by
  obtain ⟨h1, h2⟩ := ldEnt_lt pi (w * 32 + jj)
  simp only [rowV, rowAddr, rowLoc]
  rw [← srcT_eq ha h1 h2]
  have := szN_iff a h1 h2
  by_cases hz : szN a (ldEnt pi (w * 32 + jj)).1 (cpaPos.getD (ldEnt pi (w * 32 + jj)).2 0) = 16
  · rw [if_pos hz]; exact (if_pos (this.mp hz)).symm
  · rw [if_neg hz]; exact (if_neg (fun h => hz (this.mpr h))).symm

/-- An operand item of an `mma`: the `ldmatrix` register it names. -/
theorem E1_op (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin 128) {s n : Nat}
    {As Bs Cs : List SymTerm} (hl : mmaL.lookup (s, n) = some (As, Bs, Cs)) {role j : Nat} {t : SymTerm}
    (hr : role = 7 ∨ role = 8) (hj : j < 4) (ht : opTerm role j (As, Bs, Cs) = some t) {sa ja na : Nat}
    (hc : chosen t = some (tcVar sa 4 ja na)) (hja : ja < 16) :
    E1 L M₀ c i (tcVar s role j n) = some (ldmV (aOf L c) M₀ i.val sa ja na) := by
  have hrow : rowOp t = true := by
    have hc := List.all_eq_true.mp Sol.TcK512.GemmAddrG.mmaShapeOK_ok _ (Sol.TcK512.GemmAddrG.lookup_mem hl)
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    simp only [opTerm] at ht
    rcases hr with rfl | rfl
    · simp only [if_true] at ht; exact hc.1.1.2 t (List.mem_of_getElem? ht)
    · simp only [show (8 : Nat) ≠ 7 by omega, if_false, if_true] at ht; exact hc.1.2 t (List.mem_of_getElem? ht)
  obtain ⟨h1, h2, h3⟩ := tcVar_p role j n (by omega) (by omega)
  simp only [E1, tcVar, h1, h2, h3]
  rw [if_pos (by omega), hl, Option.bind_some]
  rw [ht, Option.bind_some]
  unfold rowOp at hrow
  split at hrow
  · rename_i x y hi hsel
    simp only [Bool.and_eq_true] at hrow
    obtain ⟨s1, j1, n1, hx⟩ := E0_row L M₀ c i hrow.1
    obtain ⟨s2, j2, n2, hy⟩ := E0_row L M₀ c i hrow.2
    obtain ⟨a1, b1, ha⟩ := ldmV_pair L M₀ c i.val s1 j1 n1
    obtain ⟨a2, b2, hb⟩ := ldmV_pair L M₀ c i.val s2 j2 n2
    rw [ha] at hx; rw [hb] at hy
    rw [selVar_eval hsel hx hy]
    simp only [chosen, hsel, Option.map_some, Option.some.injEq] at hc
    have h4 := tcVar_p 4 ja na (by omega) hja
    have hE : E0 L M₀ c i (tcVar sa 4 ja na) = some (ldmV (aOf L c) M₀ i.val sa ja na) := by
      have : ¬ (sa = shflSite ∧ 4 + 16 * ja + 256 * na ≤ 1) := by omega
      simp only [E0, tcVar, w0, this, if_false, h4.1, if_true, h4.2.1, h4.2.2]
    cases hi <;> simp only [Bool.false_eq_true, if_false, if_true] at hc ⊢ <;> rw [hc] <;> exact hE
  · cases hrow

/-- A's fragment element `e` of lane `l`: the global cell of the `ldmatrix` row it came from. -/
theorem fragA_eq (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (ha : InB Bd (aOf L c)) (i : Fin 128)
    {s n : Nat} {As Bs Cs : List SymTerm} (hl : mmaL.lookup (s, n) = some (As, Bs, Cs)) {sa na : Nat}
    (hA : ∀ j < 4, ∃ t, As[j]? = some t ∧ chosen t = some (tcVar sa 4 j na)) {l e : Nat} (hl32 : l < 32) (he : e < 8) :
    fragA L M₀ c i s n l e =
      if rowIn (aOf L c) (rowLoc (ldI sa na) (i.val / 32 * 32 + (8 * (e / 2) + l / 4))) then
        bfR M₀ (rowAddr (aOf L c) (ldI sa na) (i.val / 32 * 32 + (8 * (e / 2) + l / 4)) + 2 * (2 * (l % 4) + e % 2))
      else 0 := by
  obtain ⟨t, ht, hc⟩ := hA (e / 2) (by omega)
  have hE := E1_op L M₀ c (laneOf i l) hl (role := 7) (j := e / 2) (Or.inl rfl) (by omega)
    (by simp only [opTerm, if_true]; exact ht) hc (by omega)
  obtain ⟨hw, hl'⟩ := laneOf_val i hl32
  simp only [fragA, hE, Option.getD_some, ldmV, ldx4Val, hw, hl', ← ldIdx_eq, ldI]
  rcases Nat.mod_two_eq_zero_or_one e with h2 | h2
  · simp only [h2, PtxSem.Semantics.Tc.elemOfCell, Val.half, show ¬ (0 = 1) by omega, decide_false,
      Bool.false_eq_true, if_false, Option.bind_some, rowV_eq ha, bfR, Nat.add_zero]
    split_ifs <;> first | rfl | (rw [ofVal_bf16_zero]; exact Sol.TcK512.GemmEnvG.realOf_coe (0 : 𝕜))
  · simp only [h2, PtxSem.Semantics.Tc.elemOfCell, Val.half, decide_true, if_true, Option.bind_some, rowV_eq ha, bfR]
    split_ifs <;> first | rfl | (rw [ofVal_bf16_zero]; exact Sol.TcK512.GemmEnvG.realOf_coe (0 : 𝕜))

/-- B's fragment element `e` of lane `l`. -/
theorem fragB_eq (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (ha : InB Bd (aOf L c)) (i : Fin 128)
    {s n : Nat} {As Bs Cs : List SymTerm} (hl : mmaL.lookup (s, n) = some (As, Bs, Cs)) {sb nb bo : Nat}
    (hbo : bo = 0 ∨ bo = 2)
    (hB : ∀ j < 2, ∃ t, Bs[j]? = some t ∧ chosen t = some (tcVar sb 4 (bo + j) nb)) {l e : Nat} (hl32 : l < 32) (he : e < 4) :
    fragB L M₀ c i s n l e =
      if rowIn (aOf L c) (rowLoc (ldI sb nb) (i.val / 32 * 32 + (8 * (bo + e / 2) + l / 4))) then
        bfR M₀ (rowAddr (aOf L c) (ldI sb nb) (i.val / 32 * 32 + (8 * (bo + e / 2) + l / 4)) + 2 * (2 * (l % 4) + e % 2))
      else 0 := by
  obtain ⟨t, ht, hc⟩ := hB (e / 2) (by omega)
  have hE := E1_op L M₀ c (laneOf i l) hl (role := 8) (j := e / 2) (Or.inr rfl) (by omega)
    (by simp only [opTerm, show (8 : Nat) ≠ 7 by omega, if_false, if_true]; exact ht) hc (by omega)
  obtain ⟨hw, hl'⟩ := laneOf_val i hl32
  simp only [fragB, hE, Option.getD_some, ldmV, ldx4Val, hw, hl', ← ldIdx_eq, ldI]
  rcases Nat.mod_two_eq_zero_or_one e with h2 | h2
  · simp only [h2, PtxSem.Semantics.Tc.elemOfCell, Val.half, show ¬ (0 = 1) by omega, decide_false,
      Bool.false_eq_true, if_false, Option.bind_some, rowV_eq ha, bfR, Nat.add_zero]
    split_ifs <;> first | rfl | (rw [ofVal_bf16_zero]; exact Sol.TcK512.GemmEnvG.realOf_coe (0 : 𝕜))
  · simp only [h2, PtxSem.Semantics.Tc.elemOfCell, Val.half, decide_true, if_true, Option.bind_some, rowV_eq ha, bfR]
    split_ifs <;> first | rfl | (rw [ofVal_bf16_zero]; exact Sol.TcK512.GemmEnvG.realOf_coe (0 : 𝕜))
/-- The accumulator operands are 0. -/
theorem fragC_eq (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin 128) {s n : Nat}
    {As Bs Cs : List SymTerm} (hl : mmaL.lookup (s, n) = some (As, Bs, Cs)) {l e : Nat} (he : e < 4) :
    fragC L M₀ c i s n l e = 0 := by
  have hc := List.all_eq_true.mp Sol.TcK512.GemmAddrG.mmaShapeOK_ok _ (Sol.TcK512.GemmAddrG.lookup_mem hl)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  have hlen := hc.1.1.1.2
  have hjl : e < Cs.length := by omega
  have hz := hc.2 _ (List.getElem_mem hjl)
  obtain ⟨h1, h2, h3⟩ := tcVar_p 9 e n (by omega) (by omega)
  have hE : ∀ i', E1 L M₀ c i' (tcVar s 9 e n) = some (.int 0) := by
    intro i'
    unfold E1 tcVar
    simp only []
    rw [h1, if_pos (by omega), h3, hl, Option.bind_some, h2]
    simp only [opTerm, show (9 : Nat) ≠ 7 by omega, show (9 : Nat) ≠ 8 by omega, if_false,
      List.getElem?_eq_getElem hjl, Option.bind_some]
    revert hz
    cases Cs[e] <;> simp [isZero, SymTerm.evalVal]
  simp only [fragC, hE, Option.getD_some, ofVal_zero, realOf_coe]


/-! ## The products -/

theorem rowLoc_at {pi w u : Nat} (hpi : pi < 132) (hw : w < 4) (hu : u < 32) :
    rowLoc pi (w * 32 + u) = (isAPlace pi,
      (rowLoc pi (32 * w)).2 + 2 * (if isAPlace pi then 512 * roA u + coA u else 512 * roB u + coB u)) := by
  have := List.all_eq_true.mp (List.all_eq_true.mp rowOK_ok pi (List.mem_range.mpr hpi)) (w * 32 + u)
    (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  rw [show (w * 32 + u) / 32 * 32 = 32 * w by omega, show (w * 32 + u) % 32 = u by omega] at this
  exact Prod.ext this.1 this.2

theorem row_at (a : Nat → Int) {pi w u : Nat} (hpi : pi < 132) (hw : w < 4) (hu : u < 32) :
    rowAddr a pi (w * 32 + u) =
      rowAddr a pi (32 * w) + 2 * (if isAPlace pi then 512 * roA u + coA u else 512 * roB u + coB u) := by
  rw [rowAddr_eq a hpi (by omega), rowAddr_eq a hpi (by omega), rowLoc_at hpi hw hu]
  omega

/-- The A element `(r, k)` of the CTA's tile: row `r` of the tile, column `k`, as global memory holds
it where `64 cx + r < M`, and 0 past the matrix. -/
def Aval (a : Nat → Int) (M₀ : Mem 𝕜) (base r k : Nat) : 𝕜 :=
  if 64 * a 0 + (r : ℤ) < eval a mP then bfR M₀ (base + 2 * (512 * r + k)) else 0
/-- The B element `(cc, k)`, 0 past the matrix (`64 cy + cc ≥ N`). -/
def Bval (a : Nat → Int) (M₀ : Mem 𝕜) (base cc k : Nat) : 𝕜 :=
  if 64 * a 1 + (cc : ℤ) < eval a nP then bfR M₀ (base + 2 * (512 * cc + k)) else 0

theorem fragA_val (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (ha : InB Bd (aOf L c)) (i : Fin 128)
    {s n : Nat} {As Bs Cs : List SymTerm} (hl : mmaL.lookup (s, n) = some (As, Bs, Cs)) {r k : Nat}
    (hr : r < 16) (hk : k < 16) :
    fragA L M₀ c i s n (laneA r k) (idxA r k) =
      Aval (aOf L c) M₀ (aBase (aOf L c)) (RAf s n (i.val / 32) + r) (16 * chunk s n + k) := by
  have hl' : Sol.TcK512.GemmRunG.mmaL.lookup (s, n) = some (As, Bs, Cs) := hl
  obtain ⟨sa, na, sb, nb, bo, hkk, hbo, hA, hB, hia, hib, hla, hlb, hw⟩ := op_info hl'
  have hw4 : i.val / 32 < 4 := by omega
  obtain ⟨a2, a3, -, -⟩ := hw (i.val / 32) hw4
  have hks : keysOf s n = some ((sa, na), (sb, nb), bo) := by simp [keysOf, hl', hkk]
  simp only [RAf, hks]
  obtain ⟨la, ia, ra, ca, ua⟩ := a_arith r hr k hk
  rw [fragA_eq L M₀ c ha i hl hA la ia, rowLoc_at hla hw4 ua, row_at _ hla hw4 ua,
    rowAddr_eq _ hla (by omega), hia]
  simp only [if_true, Aval, rowIn]
  have hch : 16 * chunk s n < 512 := by rw [← a3]; exact Nat.mod_lt _ (by omega)
  generalize (rowLoc (ldI sa na) (32 * (i.val / 32))).2 = oa at a2 a3 ⊢
  generalize hu : 8 * (idxA r k / 2) + laneA r k / 4 = u at ra ca ua ⊢
  have hco : coA u ≤ 8 := by simp only [coA]; omega
  have hdiv : (oa + 2 * (512 * roA u + coA u)) / 1024 = oa / 2 / 512 + r := by rw [ra] at *; omega
  rw [hdiv]
  have haddr : aBase (aOf L c) + oa + 2 * (512 * roA u + coA u) + 2 * (2 * (laneA r k % 4) + idxA r k % 2) =
      aBase (aOf L c) + 2 * (512 * (oa / 2 / 512 + r) + (16 * chunk s n + k)) := by rw [ra] at *; omega
  rw [haddr]
  push_cast
  simp only [decide_eq_true_eq]

theorem fragB_val (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (ha : InB Bd (aOf L c)) (i : Fin 128)
    {s n : Nat} {As Bs Cs : List SymTerm} (hl : mmaL.lookup (s, n) = some (As, Bs, Cs)) {cc k : Nat}
    (hc8 : cc < 8) (hk : k < 16) :
    fragB L M₀ c i s n (laneB k cc) (idxB k cc) =
      Bval (aOf L c) M₀ (bBase (aOf L c)) (RBf s n (i.val / 32) + cc + 8 * boF s n) (16 * chunk s n + k) := by
  have hl' : Sol.TcK512.GemmRunG.mmaL.lookup (s, n) = some (As, Bs, Cs) := hl
  obtain ⟨sa, na, sb, nb, bo, hkk, hbo, hA, hB, hia, hib, hla, hlb, hw⟩ := op_info hl'
  have hw4 : i.val / 32 < 4 := by omega
  obtain ⟨-, -, b2, b3⟩ := hw (i.val / 32) hw4
  have hks : keysOf s n = some ((sa, na), (sb, nb), bo) := by simp [keysOf, hl', hkk]
  simp only [RBf, boF, hks]
  obtain ⟨lb, ib, rb, cb, ub⟩ := b_arith bo hbo cc hc8 k hk
  rw [fragB_eq L M₀ c ha i hl hbo hB lb ib, rowLoc_at hlb hw4 ub, row_at _ hlb hw4 ub,
    rowAddr_eq _ hlb (by omega), hib]
  simp only [Bool.false_eq_true, if_false, Bval, rowIn]
  have hch : 16 * chunk s n < 512 := by rw [← b3]; exact Nat.mod_lt _ (by omega)
  generalize (rowLoc (ldI sb nb) (32 * (i.val / 32))).2 = ob at b2 b3 ⊢
  generalize hu : 8 * (bo + idxB k cc / 2) + laneB k cc / 4 = u at rb cb ub ⊢
  have hco : coB u ≤ 8 := by simp only [coB]; omega
  have hdiv : (ob + 2 * (512 * roB u + coB u)) / 1024 = ob / 2 / 512 + cc + 8 * bo := by rw [rb] at *; omega
  rw [hdiv]
  have haddr : bBase (aOf L c) + ob + 2 * (512 * roB u + coB u) + 2 * (2 * (laneB k cc % 4) + idxB k cc % 2) =
      bBase (aOf L c) + 2 * (512 * (ob / 2 / 512 + cc + 8 * bo) + (16 * chunk s n + k)) := by rw [rb] at *; omega
  rw [haddr]
  push_cast
  simp only [decide_eq_true_eq]

/-- An `mma`'s product: row `RA + r` of the CTA's A tile against row `RB + cc + 8 bo` of its B tile,
over the 16 columns of its k-chunk, each element 0 past the matrix. -/
theorem prod_eq (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (ha : InB Bd (aOf L c)) (i : Fin 128)
    {s n : Nat} {As Bs Cs : List SymTerm} (hl : mmaL.lookup (s, n) = some (As, Bs, Cs)) {j : Nat} (hj : j < 4) :
      mmaAcc (fragA L M₀ c i s n) (fragB L M₀ c i s n) (fragC L M₀ c i s n) (i.val % 32) j =
        (List.range 16).foldl (fun acc k => acc +
          Aval (aOf L c) M₀ (aBase (aOf L c)) (RAf s n (i.val / 32) + (MmaShape.cAt (i.val % 32) j).1) (16 * chunk s n + k) *
          Bval (aOf L c) M₀ (bBase (aOf L c)) (RBf s n (i.val / 32) + (MmaShape.cAt (i.val % 32) j).2 + 8 * boF s n)
            (16 * chunk s n + k)) 0 := by
  have hcAt := MmaShape.cAt_spec (i.val % 32) (by omega) j hj
  have hr : (MmaShape.cAt (i.val % 32) j).1 < 16 := by rw [hcAt]; omega
  have hc8 : (MmaShape.cAt (i.val % 32) j).2 < 8 := by rw [hcAt]; omega
  unfold mmaAcc
  rw [fragC_eq L M₀ c i hl hj]
  apply foldl_congr'
  intro acc k hk'
  have hk16 : k < 16 := List.mem_range.mp hk'
  rw [fragA_val L M₀ c ha i hl hr hk16, fragB_val L M₀ c ha i hl hc8 hk16]

end Sol.TcK512.GemmFragE
