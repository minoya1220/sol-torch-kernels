import Sol.TcK512.GemmGridG

/-! # The GEMM's function: fragments as A and B elements

Each `mma` fragment element is a global bf16 cell of A or B, and each `mma` product is the sum,
over its 16-column k-chunk, of A's row against B's row. Tables: the copies' sources (`srcT`), the
`ldmatrix` rows' addresses (`rowOK`), the operands' `ldmatrix` registers and blocks (`opOK`). -/

namespace Sol.TcK512.GemmFragG
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.TcK512.GemmRunG Sol.TcK512.GemmAddrG Sol.TcK512.GemmEnvG Sol.TcK512.GemmInvG
open PtxSem.Symbolic.Reconstruct.TermEquiv
open Sol.Tc.Poly (pev ival eval InB allDvd sub add scale mul atom const asConst)

-- The copies' recorded keys, by copy place index.
set_option maxRecDepth 100000 in
#lit cpaKeyL : List (Nat × Nat) := (List.range 64).map fun i => keyAt (cpaPos.getD i 0)

def cpaKeyOK : Bool := (List.range 64).all fun i => cpaKeyL.getD i (0, 0) == keyAt (cpaPos.getD i 0)

set_option maxRecDepth 100000 in
theorem cpaKeyOK_ok : cpaKeyOK = true := by decide +kernel

/-- The A tile's base for the CTA (`pA + 2 · 512 · 64 cx`) and the B tile's (`pB + 2 · 512 · 64 cy`). -/
def baseAP : Sol.Tc.Poly.Poly := add (scale 16 (atom 4)) (add (scale 65536 (atom 0)) (scale 65536 (mul mP (atom 7))))
def baseBP : Sol.Tc.Poly.Poly := add (scale 16 (atom 5)) (add (scale 65536 (atom 1)) (scale 65536 (mul nP (atom 7))))
def aBase (a : Nat → Int) : Nat := (eval a baseAP).toNat
def bBase (a : Nat → Int) : Nat := (eval a baseBP).toNat

/-- A copy source by tile and offset: `(true, o)` for the A tile's base plus `o`, `(false, o)` for B's. -/
def locOf (p : Sol.Tc.Poly.Poly) : Bool × Nat :=
  match asConst (sub p baseAP) with
  | some o => (true, o.toNat)
  | none => match asConst (sub p baseBP) with
    | some o => (false, o.toNat)
    | none => (true, 0)

/-- `srcP` by the recorded key. -/
def srcPK (t i : Nat) : Sol.Tc.Poly.Poly :=
  match cpaL.lookup (cpaKeyL.getD i (0, 0)) with | some (_, S, _) => (pev (CT t) S).getD [] | none => []

theorem srcPK_eq {t i : Nat} (hi : i < 64) : srcPK t i = srcP t (cpaPos.getD i 0) := by
  have h := List.all_eq_true.mp cpaKeyOK_ok i (List.mem_range.mpr hi)
  simp only [beq_iff_eq] at h
  unfold srcPK srcP cpaAt
  rw [h]
  rfl

-- The copies' global sources by tile and offset, at `[t][i]` for `q` the `i`-th copy place.
set_option maxRecDepth 100000 in
#lit srcLT : List (List (Bool × Nat)) := (List.range 128).map fun t => (List.range 64).map fun i => locOf (srcPK t i)

/-- The table, and each source exactly its tile's base plus the offset. -/
def srcTOK : Bool := srcLT == ((List.range 128).map fun t => (List.range 64).map fun i => locOf (srcPK t i)) &&
  (List.range 128).all fun t => (List.range 64).all fun i =>
    let lo := locOf (srcPK t i)
    sub (srcPK t i) (add (if lo.1 then baseAP else baseBP) (const lo.2)) == []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem srcT_lit : srcLT = ((List.range 128).map fun t => (List.range 64).map fun i => locOf (srcPK t i)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem srcT_c0 : (List.range' 0 32).all (fun t => (List.range 64).all fun i =>
    let lo := locOf (srcPK t i)
    sub (srcPK t i) (add (if lo.1 then baseAP else baseBP) (const lo.2)) == []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem srcT_c1 : (List.range' 32 32).all (fun t => (List.range 64).all fun i =>
    let lo := locOf (srcPK t i)
    sub (srcPK t i) (add (if lo.1 then baseAP else baseBP) (const lo.2)) == []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem srcT_c2 : (List.range' 64 32).all (fun t => (List.range 64).all fun i =>
    let lo := locOf (srcPK t i)
    sub (srcPK t i) (add (if lo.1 then baseAP else baseBP) (const lo.2)) == []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem srcT_c3 : (List.range' 96 32).all (fun t => (List.range 64).all fun i =>
    let lo := locOf (srcPK t i)
    sub (srcPK t i) (add (if lo.1 then baseAP else baseBP) (const lo.2)) == []) = true := by decide +kernel

theorem srcTOK_ok : srcTOK = true := by
  unfold srcTOK
  rw [Bool.and_eq_true]
  refine ⟨beq_iff_eq.mpr srcT_lit, List.all_eq_true.mpr fun t ht => ?_⟩
  have ht' := List.mem_range.mp ht
  by_cases h0 : t < 32
  · exact List.all_eq_true.mp srcT_c0 t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : t < 64
  · exact List.all_eq_true.mp srcT_c1 t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : t < 96
  · exact List.all_eq_true.mp srcT_c2 t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp srcT_c3 t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem base_nonneg {a : Nat → Int} (ha : InB Bd a) : 0 ≤ eval a baseAP ∧ 0 ≤ eval a baseBP := by
  have h4 := (ha 4).1; have h5 := (ha 5).1; have h0 := (ha 0).1; have h1 := (ha 1).1
  have h2 := (ha 2).1; have h3 := (ha 3).1; have h7 := (ha 7).1
  simp only [baseAP, baseBP, mP, nP, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_atom,
    Sol.Tc.Poly.eval_mul, Sol.Tc.Poly.eval_const]
  constructor <;> nlinarith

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

/-- The tile and offset of row `t` (`32 w + jj`) of the `ldmatrix` at place index `pi`. -/
def rowLoc (pi t : Nat) : Bool × Nat := let e := ldEnt pi t; (srcLT.getD e.1 []).getD e.2 (true, 0)
/-- Its global address. -/
def rowAddr (a : Nat → Int) (pi t : Nat) : Nat :=
  (if (rowLoc pi t).1 then aBase a else bBase a) + (rowLoc pi t).2

/-- Row and column offsets of an `ldmatrix.x4` lane's row: A's 16×16 block (matrices by rows, then
columns), B's two 8×16 blocks (rows 0-7 and 16-23 of a 32-row strip, by columns). -/
def roA (u : Nat) : Nat := u % 16
def coA (u : Nat) : Nat := 8 * (u / 16)
def roB (u : Nat) : Nat := u % 8 + 16 * (u / 16)
def coB (u : Nat) : Nat := 8 * (u % 16 / 8)

def isAPlace (pi : Nat) : Bool := (rowLoc pi 0).1

/-- Each `ldmatrix` row's tile and offset, from its warp's first. -/
def rowOK : Bool := (List.range 132).all fun pi => (List.range 128).all fun t =>
  (rowLoc pi t).1 == isAPlace pi &&
  (rowLoc pi t).2 == (rowLoc pi (t / 32 * 32)).2 +
    2 * (if isAPlace pi then 512 * roA (t % 32) + coA (t % 32) else 512 * roB (t % 32) + coB (t % 32))

set_option maxRecDepth 100000 in
theorem rowOK_c0 : (List.range' 0 33).all (fun pi => (List.range 128).all fun t =>
  (rowLoc pi t).1 == isAPlace pi &&
  (rowLoc pi t).2 == (rowLoc pi (t / 32 * 32)).2 +
    2 * (if isAPlace pi then 512 * roA (t % 32) + coA (t % 32) else 512 * roB (t % 32) + coB (t % 32))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_c1 : (List.range' 33 33).all (fun pi => (List.range 128).all fun t =>
  (rowLoc pi t).1 == isAPlace pi &&
  (rowLoc pi t).2 == (rowLoc pi (t / 32 * 32)).2 +
    2 * (if isAPlace pi then 512 * roA (t % 32) + coA (t % 32) else 512 * roB (t % 32) + coB (t % 32))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_c2 : (List.range' 66 33).all (fun pi => (List.range 128).all fun t =>
  (rowLoc pi t).1 == isAPlace pi &&
  (rowLoc pi t).2 == (rowLoc pi (t / 32 * 32)).2 +
    2 * (if isAPlace pi then 512 * roA (t % 32) + coA (t % 32) else 512 * roB (t % 32) + coB (t % 32))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_c3 : (List.range' 99 33).all (fun pi => (List.range 128).all fun t =>
  (rowLoc pi t).1 == isAPlace pi &&
  (rowLoc pi t).2 == (rowLoc pi (t / 32 * 32)).2 +
    2 * (if isAPlace pi then 512 * roA (t % 32) + coA (t % 32) else 512 * roB (t % 32) + coB (t % 32))) = true := by decide +kernel

theorem rowOK_ok : rowOK = true := by
  unfold rowOK
  refine List.all_eq_true.mpr fun pi hp => ?_
  have hp' := List.mem_range.mp hp
  by_cases h0 : pi < 33
  · exact List.all_eq_true.mp rowOK_c0 pi (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : pi < 66
  · exact List.all_eq_true.mp rowOK_c1 pi (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : pi < 99
  · exact List.all_eq_true.mp rowOK_c2 pi (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp rowOK_c3 pi (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

-- The `ldmatrix` places' recorded keys.
set_option maxRecDepth 100000 in
#lit ldKeyL : List (Nat × Nat) := ldmPosL.map keyAt

def ldKeyOK : Bool := ldKeyL == ldmPosL.map keyAt

set_option maxRecDepth 100000 in
theorem ldKeyOK_ok : ldKeyOK = true := by decide +kernel

theorem ldIdx_eq (s n : Nat) : ldIdx s n = ldKeyL.findIdx (· == (s, n)) := by
  have h : ldKeyL = ldmPosL.map keyAt := by simpa [ldKeyOK] using ldKeyOK_ok
  rw [h, ldIdx, List.findIdx_map]
  rfl

/-- The `ldmatrix` place index of a key, by the table. -/
def ldI (s n : Nat) : Nat := ldKeyL.findIdx (· == (s, n))

/-- The variable an operand term reads. -/
def chosen (t : SymTerm) : Option Var := (selVar t).map fun (x, y, hi) => if hi then y else x

/-- The k-chunk an `mma` covers: 16 columns, `4 n` plus its position in the loop body. -/
def chunk (s n : Nat) : Nat := 4 * n + (if s < 490 then 0 else if s < 540 then 1 else if s < 600 then 2 else 3)

/-- The A and B `ldmatrix` keys an `mma` reads, and B's first register. -/
def opKeys (As Bs : List SymTerm) : Option ((Nat × Nat) × (Nat × Nat) × Nat) :=
  match (As.head?.bind chosen), (Bs.head?.bind chosen) with
  | some (.warpValue sa pa 0), some (.warpValue sb pb 0) => some ((sa, pa / 256), (sb, pb / 256), pb / 16 % 16)
  | _, _ => none

/-- Every `mma`'s operands: A the four registers of one `ldmatrix`, B two consecutive ones of
another; the A rows' block at A's row `RA` and column `16 chunk`, B's at B's row `RB`. -/
def opOK : Bool := mmaL.all fun ((s, n), As, Bs, _) =>
  match opKeys As Bs with
  | some ((sa, na), (sb, nb), bo) =>
    As.length == 4 && Bs.length == 2 && (bo == 0 || bo == 2) &&
    (List.range 4).all (fun j => (As[j]?.bind chosen) == some (tcVar sa 4 j na)) &&
    (List.range 2).all (fun j => (Bs[j]?.bind chosen) == some (tcVar sb 4 (bo + j) nb)) &&
    isAPlace (ldI sa na) && !isAPlace (ldI sb nb) && decide (ldI sa na < 132) && decide (ldI sb nb < 132) &&
    (List.range 4).all fun w =>
      let a := (rowLoc (ldI sa na) (32 * w)).2
      let b := (rowLoc (ldI sb nb) (32 * w)).2
      a % 2 == 0 && a / 2 % 512 == 16 * chunk s n && b % 2 == 0 && b / 2 % 512 == 16 * chunk s n
  | none => false

set_option maxRecDepth 100000 in
theorem opOK_0 : (List.take 64 mmaL).all (fun ((s, n), As, Bs, _) =>
  match opKeys As Bs with
  | some ((sa, na), (sb, nb), bo) =>
    As.length == 4 && Bs.length == 2 && (bo == 0 || bo == 2) &&
    (List.range 4).all (fun j => (As[j]?.bind chosen) == some (tcVar sa 4 j na)) &&
    (List.range 2).all (fun j => (Bs[j]?.bind chosen) == some (tcVar sb 4 (bo + j) nb)) &&
    isAPlace (ldI sa na) && !isAPlace (ldI sb nb) && decide (ldI sa na < 132) && decide (ldI sb nb < 132) &&
    (List.range 4).all fun w =>
      let a := (rowLoc (ldI sa na) (32 * w)).2
      let b := (rowLoc (ldI sb nb) (32 * w)).2
      a % 2 == 0 && a / 2 % 512 == 16 * chunk s n && b % 2 == 0 && b / 2 % 512 == 16 * chunk s n
  | none => false) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem opOK_1 : (List.take 64 (List.drop 64 mmaL)).all (fun ((s, n), As, Bs, _) =>
  match opKeys As Bs with
  | some ((sa, na), (sb, nb), bo) =>
    As.length == 4 && Bs.length == 2 && (bo == 0 || bo == 2) &&
    (List.range 4).all (fun j => (As[j]?.bind chosen) == some (tcVar sa 4 j na)) &&
    (List.range 2).all (fun j => (Bs[j]?.bind chosen) == some (tcVar sb 4 (bo + j) nb)) &&
    isAPlace (ldI sa na) && !isAPlace (ldI sb nb) && decide (ldI sa na < 132) && decide (ldI sb nb < 132) &&
    (List.range 4).all fun w =>
      let a := (rowLoc (ldI sa na) (32 * w)).2
      let b := (rowLoc (ldI sb nb) (32 * w)).2
      a % 2 == 0 && a / 2 % 512 == 16 * chunk s n && b % 2 == 0 && b / 2 % 512 == 16 * chunk s n
  | none => false) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem opOK_2 : (List.take 64 (List.drop 64 (List.drop 64 mmaL))).all (fun ((s, n), As, Bs, _) =>
  match opKeys As Bs with
  | some ((sa, na), (sb, nb), bo) =>
    As.length == 4 && Bs.length == 2 && (bo == 0 || bo == 2) &&
    (List.range 4).all (fun j => (As[j]?.bind chosen) == some (tcVar sa 4 j na)) &&
    (List.range 2).all (fun j => (Bs[j]?.bind chosen) == some (tcVar sb 4 (bo + j) nb)) &&
    isAPlace (ldI sa na) && !isAPlace (ldI sb nb) && decide (ldI sa na < 132) && decide (ldI sb nb < 132) &&
    (List.range 4).all fun w =>
      let a := (rowLoc (ldI sa na) (32 * w)).2
      let b := (rowLoc (ldI sb nb) (32 * w)).2
      a % 2 == 0 && a / 2 % 512 == 16 * chunk s n && b % 2 == 0 && b / 2 % 512 == 16 * chunk s n
  | none => false) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem opOK_3 : (List.drop 64 (List.drop 64 (List.drop 64 mmaL))).all (fun ((s, n), As, Bs, _) =>
  match opKeys As Bs with
  | some ((sa, na), (sb, nb), bo) =>
    As.length == 4 && Bs.length == 2 && (bo == 0 || bo == 2) &&
    (List.range 4).all (fun j => (As[j]?.bind chosen) == some (tcVar sa 4 j na)) &&
    (List.range 2).all (fun j => (Bs[j]?.bind chosen) == some (tcVar sb 4 (bo + j) nb)) &&
    isAPlace (ldI sa na) && !isAPlace (ldI sb nb) && decide (ldI sa na < 132) && decide (ldI sb nb < 132) &&
    (List.range 4).all fun w =>
      let a := (rowLoc (ldI sa na) (32 * w)).2
      let b := (rowLoc (ldI sb nb) (32 * w)).2
      a % 2 == 0 && a / 2 % 512 == 16 * chunk s n && b % 2 == 0 && b / 2 % 512 == 16 * chunk s n
  | none => false) = true := by decide +kernel

theorem opOK_ok : opOK = true := by
  unfold opOK
  rw [← List.take_append_drop 64 mmaL, List.all_append, Bool.and_eq_true]
  refine ⟨opOK_0, ?_⟩
  rw [← List.take_append_drop 64 (List.drop 64 mmaL), List.all_append, Bool.and_eq_true]
  refine ⟨opOK_1, ?_⟩
  rw [← List.take_append_drop 64 (List.drop 64 (List.drop 64 mmaL)), List.all_append, Bool.and_eq_true]
  refine ⟨opOK_2, ?_⟩
  exact opOK_3

/-! ## Fragment elements as global elements -/

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The real a bf16 cell of global memory holds (0 if none). -/
def bfR (M₀ : Mem 𝕜) (a : Nat) : 𝕜 := realOf (FP.ofVal .bf16 ((M₀.load a .w16).getD (.int 0)))

theorem rowLoc_flag {pi t : Nat} (hpi : pi < 132) (ht : t < 128) : (rowLoc pi t).1 = isAPlace pi := by
  have := List.all_eq_true.mp (List.all_eq_true.mp rowOK_ok pi (List.mem_range.mpr hpi)) t (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this.1

theorem rowAddr_eq (a : Nat → Int) {pi t : Nat} (hpi : pi < 132) (ht : t < 128) :
    rowAddr a pi t = (if isAPlace pi then aBase a else bBase a) + (rowLoc pi t).2 := by
  simp only [rowAddr, rowLoc_flag hpi ht]

theorem rowV_eq {a : Nat → Int} (ha : InB Bd a) (M₀ : Mem 𝕜) (pi w jj col : Nat) :
    rowV a M₀ pi w jj col = (M₀.load (rowAddr a pi (w * 32 + jj) + 2 * col) .w16).getD (.int 0) := by
  obtain ⟨h1, h2⟩ := ldEnt_lt pi (w * 32 + jj)
  simp only [rowV, rowAddr, rowLoc]
  rw [← srcT_eq ha h1 h2]
  rfl

/-- An operand item of an `mma`: the `ldmatrix` register it names. -/
theorem E1_op (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin 128) {s n : Nat}
    {As Bs Cs : List SymTerm} (hl : mmaL.lookup (s, n) = some (As, Bs, Cs)) {role j : Nat} {t : SymTerm}
    (hr : role = 7 ∨ role = 8) (hj : j < 4) (ht : opTerm role j (As, Bs, Cs) = some t) {sa ja na : Nat}
    (hc : chosen t = some (tcVar sa 4 ja na)) (hja : ja < 16) :
    E1 L M₀ c i (tcVar s role j n) = some (ldmV (aOf L c) M₀ i.val sa ja na) := by
  have hrow : rowOp t = true := by
    have hc := List.all_eq_true.mp mmaShapeOK_ok _ (lookup_mem hl)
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

/-- What `opOK` says of one `mma`. -/
theorem op_info {s n : Nat} {As Bs Cs : List SymTerm} (hl : mmaL.lookup (s, n) = some (As, Bs, Cs)) :
    ∃ sa na sb nb bo, opKeys As Bs = some ((sa, na), (sb, nb), bo) ∧ (bo = 0 ∨ bo = 2) ∧
      (∀ j < 4, ∃ t, As[j]? = some t ∧ chosen t = some (tcVar sa 4 j na)) ∧
      (∀ j < 2, ∃ t, Bs[j]? = some t ∧ chosen t = some (tcVar sb 4 (bo + j) nb)) ∧
      isAPlace (ldI sa na) = true ∧ isAPlace (ldI sb nb) = false ∧ ldI sa na < 132 ∧ ldI sb nb < 132 ∧
      ∀ w < 4, (rowLoc (ldI sa na) (32 * w)).2 % 2 = 0 ∧
        (rowLoc (ldI sa na) (32 * w)).2 / 2 % 512 = 16 * chunk s n ∧
        (rowLoc (ldI sb nb) (32 * w)).2 % 2 = 0 ∧
        (rowLoc (ldI sb nb) (32 * w)).2 / 2 % 512 = 16 * chunk s n := by
  have hok := List.all_eq_true.mp opOK_ok _ (lookup_mem hl)
  simp only at hok
  split at hok
  · rename_i sa na sb nb bo hk
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.all_eq_true, List.mem_range,
      Bool.not_eq_true', decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hbo⟩, hA⟩, hB⟩, hia⟩, hib⟩, hla⟩, hlb⟩, hw⟩ := hok
    refine ⟨sa, na, sb, nb, bo, hk, hbo, fun j hj => ?_, fun j hj => ?_, hia, hib, hla, hlb, fun w hw4 => ?_⟩
    · have := hA j hj
      rcases h : As[j]? with _ | t
      · rw [h] at this; cases this
      · rw [h] at this; exact ⟨t, rfl, by simpa using this⟩
    · have := hB j hj
      rcases h : Bs[j]? with _ | t
      · rw [h] at this; cases this
      · rw [h] at this; exact ⟨t, rfl, by simpa using this⟩
    · have := hw w hw4
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
      exact ⟨h1, h2, h3, h4⟩
  · cases hok

theorem laneOf_val (i : Fin 128) {l : Nat} (hl : l < 32) :
    (laneOf i l).val / 32 = i.val / 32 ∧ (laneOf i l).val % 32 = l := by
  simp only [laneOf]; omega

/-- A's fragment element `e` of lane `l`: the global cell of the `ldmatrix` row it came from. -/
theorem fragA_eq (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (ha : InB Bd (aOf L c)) (i : Fin 128)
    {s n : Nat} {As Bs Cs : List SymTerm} (hl : mmaL.lookup (s, n) = some (As, Bs, Cs)) {sa na : Nat}
    (hA : ∀ j < 4, ∃ t, As[j]? = some t ∧ chosen t = some (tcVar sa 4 j na)) {l e : Nat} (hl32 : l < 32) (he : e < 8) :
    fragA L M₀ c i s n l e =
      bfR M₀ (rowAddr (aOf L c) (ldI sa na) (i.val / 32 * 32 + (8 * (e / 2) + l / 4)) + 2 * (2 * (l % 4) + e % 2)) := by
  obtain ⟨t, ht, hc⟩ := hA (e / 2) (by omega)
  have hE := E1_op L M₀ c (laneOf i l) hl (role := 7) (j := e / 2) (Or.inl rfl) (by omega)
    (by simp only [opTerm, if_true]; exact ht) hc (by omega)
  obtain ⟨hw, hl'⟩ := laneOf_val i hl32
  simp only [fragA, hE, Option.getD_some, ldmV, ldx4Val, hw, hl', ← ldIdx_eq, ldI]
  rcases Nat.mod_two_eq_zero_or_one e with h2 | h2
  · simp only [h2, PtxSem.Semantics.Tc.elemOfCell, Val.half, show ¬ (0 = 1) by omega, decide_false,
      Bool.false_eq_true, if_false, Option.bind_some, rowV_eq ha, bfR, Nat.add_zero]
  · simp only [h2, PtxSem.Semantics.Tc.elemOfCell, Val.half, decide_true, if_true, Option.bind_some, rowV_eq ha, bfR]

/-- B's fragment element `e` of lane `l`. -/
theorem fragB_eq (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (ha : InB Bd (aOf L c)) (i : Fin 128)
    {s n : Nat} {As Bs Cs : List SymTerm} (hl : mmaL.lookup (s, n) = some (As, Bs, Cs)) {sb nb bo : Nat}
    (hbo : bo = 0 ∨ bo = 2)
    (hB : ∀ j < 2, ∃ t, Bs[j]? = some t ∧ chosen t = some (tcVar sb 4 (bo + j) nb)) {l e : Nat} (hl32 : l < 32) (he : e < 4) :
    fragB L M₀ c i s n l e =
      bfR M₀ (rowAddr (aOf L c) (ldI sb nb) (i.val / 32 * 32 + (8 * (bo + e / 2) + l / 4)) + 2 * (2 * (l % 4) + e % 2)) := by
  obtain ⟨t, ht, hc⟩ := hB (e / 2) (by omega)
  have hE := E1_op L M₀ c (laneOf i l) hl (role := 8) (j := e / 2) (Or.inr rfl) (by omega)
    (by simp only [opTerm, show (8 : Nat) ≠ 7 by omega, if_false, if_true]; exact ht) hc (by omega)
  obtain ⟨hw, hl'⟩ := laneOf_val i hl32
  simp only [fragB, hE, Option.getD_some, ldmV, ldx4Val, hw, hl', ← ldIdx_eq, ldI]
  rcases Nat.mod_two_eq_zero_or_one e with h2 | h2
  · simp only [h2, PtxSem.Semantics.Tc.elemOfCell, Val.half, show ¬ (0 = 1) by omega, decide_false,
      Bool.false_eq_true, if_false, Option.bind_some, rowV_eq ha, bfR, Nat.add_zero]
  · simp only [h2, PtxSem.Semantics.Tc.elemOfCell, Val.half, decide_true, if_true, Option.bind_some, rowV_eq ha, bfR]
/-- The accumulator operands are 0. -/
theorem fragC_eq (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin 128) {s n : Nat}
    {As Bs Cs : List SymTerm} (hl : mmaL.lookup (s, n) = some (As, Bs, Cs)) {l e : Nat} (he : e < 4) :
    fragC L M₀ c i s n l e = 0 := by
  have hc := List.all_eq_true.mp mmaShapeOK_ok _ (lookup_mem hl)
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

theorem a_arith : ∀ r, r < 16 → ∀ k, k < 16 → laneA r k < 32 ∧ idxA r k < 8 ∧
    roA (8 * (idxA r k / 2) + laneA r k / 4) = r ∧
    coA (8 * (idxA r k / 2) + laneA r k / 4) + (2 * (laneA r k % 4) + idxA r k % 2) = k ∧
    8 * (idxA r k / 2) + laneA r k / 4 < 32 := by decide

theorem b_arith : ∀ bo, bo = 0 ∨ bo = 2 → ∀ cc, cc < 8 → ∀ k, k < 16 → laneB k cc < 32 ∧ idxB k cc < 4 ∧
    roB (8 * (bo + idxB k cc / 2) + laneB k cc / 4) = cc + 8 * bo ∧
    coB (8 * (bo + idxB k cc / 2) + laneB k cc / 4) + (2 * (laneB k cc % 4) + idxB k cc % 2) = k ∧
    8 * (bo + idxB k cc / 2) + laneB k cc / 4 < 32 := by
  intro bo hbo; rcases hbo with rfl | rfl <;> decide

theorem row_at (a : Nat → Int) {pi w u : Nat} (hpi : pi < 132) (hw : w < 4) (hu : u < 32) :
    rowAddr a pi (w * 32 + u) =
      rowAddr a pi (32 * w) + 2 * (if isAPlace pi then 512 * roA u + coA u else 512 * roB u + coB u) := by
  have := List.all_eq_true.mp (List.all_eq_true.mp rowOK_ok pi (List.mem_range.mpr hpi)) (w * 32 + u)
    (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  rw [rowAddr_eq a hpi (by omega), rowAddr_eq a hpi (by omega), this.2,
    show (w * 32 + u) / 32 * 32 = 32 * w by omega, show (w * 32 + u) % 32 = u by omega]
  omega

/-- The A element `(r, k)` of the problem: row `r` of A, column `k`, as global memory holds it. -/
def Aval (M₀ : Mem 𝕜) (base r k : Nat) : 𝕜 := bfR M₀ (base + 2 * (512 * r + k))
/-- The B element `(cc, k)`: row `cc` of B (column `cc` of the product), column `k`. -/
def Bval (M₀ : Mem 𝕜) (base cc k : Nat) : 𝕜 := bfR M₀ (base + 2 * (512 * cc + k))

theorem foldl_congr' {α β : Type} {f g : α → β → α} : ∀ (l : List β) (a : α),
    (∀ acc x, x ∈ l → f acc x = g acc x) → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | x :: l, a, h => by
    simp only [List.foldl_cons]
    rw [h a x (by simp)]
    exact foldl_congr' l _ (fun acc y hy => h acc y (by simp [hy]))

theorem base_eq {x b ch : Nat} (h1 : b ≤ x) (h2 : (x - b) % 2 = 0) (h3 : (x - b) / 2 % 512 = 16 * ch) :
    x = b + 2 * (512 * ((x - b) / 2 / 512) + 16 * ch) := by omega

/-- An `mma`'s operand keys and B's first register, by its key. -/
def keysOf (s n : Nat) : Option ((Nat × Nat) × (Nat × Nat) × Nat) :=
  (mmaL.lookup (s, n)).bind fun x => opKeys x.1 x.2.1

/-- The A row of warp `w`'s block at `mma` key `(s, n)`. -/
def RAf (s n w : Nat) : Nat := match keysOf s n with
  | some ((sa, na), _, _) => (rowLoc (ldI sa na) (32 * w)).2 / 2 / 512
  | none => 0
/-- The B row of the block. -/
def RBf (s n w : Nat) : Nat := match keysOf s n with
  | some (_, (sb, nb), _) => (rowLoc (ldI sb nb) (32 * w)).2 / 2 / 512
  | none => 0
/-- B's first register: 0 or 2. -/
def boF (s n : Nat) : Nat := match keysOf s n with
  | some (_, _, bo) => bo
  | none => 0

/-- An `mma`'s product: row `RA + r` of the CTA's A tile against row `RB + cc + 8 bo` of its B tile,
over the 16 columns of its k-chunk. -/
theorem prod_eq (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (ha : InB Bd (aOf L c)) (i : Fin 128)
    {s n : Nat} {As Bs Cs : List SymTerm} (hl : mmaL.lookup (s, n) = some (As, Bs, Cs)) {j : Nat} (hj : j < 4) :
      mmaAcc (fragA L M₀ c i s n) (fragB L M₀ c i s n) (fragC L M₀ c i s n) (i.val % 32) j =
        (List.range 16).foldl (fun acc k => acc +
          Aval M₀ (aBase (aOf L c)) (RAf s n (i.val / 32) + (MmaShape.cAt (i.val % 32) j).1) (16 * chunk s n + k) *
          Bval M₀ (bBase (aOf L c)) (RBf s n (i.val / 32) + (MmaShape.cAt (i.val % 32) j).2 + 8 * boF s n)
            (16 * chunk s n + k)) 0 := by
  obtain ⟨sa, na, sb, nb, bo, hk, hbo, hA, hB, hia, hib, hla, hlb, hw⟩ := op_info hl
  have hw4 : i.val / 32 < 4 := by omega
  obtain ⟨a2, a3, b2, b3⟩ := hw (i.val / 32) hw4
  have hks : keysOf s n = some ((sa, na), (sb, nb), bo) := by simp [keysOf, hl, hk]
  simp only [RAf, RBf, boF, hks]
  have hcAt := MmaShape.cAt_spec (i.val % 32) (by omega) j hj
  have hr : (MmaShape.cAt (i.val % 32) j).1 < 16 := by rw [hcAt]; omega
  have hc8 : (MmaShape.cAt (i.val % 32) j).2 < 8 := by rw [hcAt]; omega
  unfold mmaAcc
  rw [fragC_eq L M₀ c i hl hj]
  apply foldl_congr'
  intro acc k hk'
  have hk16 : k < 16 := List.mem_range.mp hk'
  generalize hR : (MmaShape.cAt (i.val % 32) j).1 = r at hr ⊢
  generalize hC : (MmaShape.cAt (i.val % 32) j).2 = cc at hc8 ⊢
  obtain ⟨la, ia, ra, ca, ua⟩ := a_arith r hr k hk16
  obtain ⟨lb, ib, rb, cb, ub⟩ := b_arith bo hbo cc hc8 k hk16
  rw [fragA_eq L M₀ c ha i hl hA la ia, fragB_eq L M₀ c ha i hl hbo hB lb ib]
  rw [show i.val / 32 * 32 = (i.val / 32) * 32 from rfl, row_at (aOf L c) hla hw4 ua, row_at (aOf L c) hlb hw4 ub,
    hia, hib, rowAddr_eq (aOf L c) hla (by omega), rowAddr_eq (aOf L c) hlb (by omega), hia, hib]
  simp only [if_true, Bool.false_eq_true, if_false]
  simp only [Aval, Bval]
  have hch : 16 * chunk s n < 512 := by rw [← a3]; exact Nat.mod_lt _ (by omega)
  generalize (rowLoc (ldI sa na) (32 * (i.val / 32))).2 = oa at a2 a3 ⊢
  generalize (rowLoc (ldI sb nb) (32 * (i.val / 32))).2 = ob at b2 b3 ⊢
  generalize aBase (aOf L c) = a0
  generalize bBase (aOf L c) = b0
  generalize chunk s n = ch at hch a3 b3 ⊢
  rw [show a0 + oa +
      2 * (512 * roA (8 * (idxA r k / 2) + laneA r k / 4) + coA (8 * (idxA r k / 2) + laneA r k / 4)) +
      2 * (2 * (laneA r k % 4) + idxA r k % 2) = a0 + 2 * (512 * (oa / 2 / 512 + r) + (16 * ch + k)) by rw [ra]; omega]
  rw [show b0 + ob +
      2 * (512 * roB (8 * (bo + idxB k cc / 2) + laneB k cc / 4) + coB (8 * (bo + idxB k cc / 2) + laneB k cc / 4)) +
      2 * (2 * (laneB k cc % 4) + idxB k cc % 2) = b0 + 2 * (512 * (ob / 2 / 512 + cc + 8 * bo) + (16 * ch + k)) by
    rw [rb]; omega]

end Sol.TcK512.GemmFragG
