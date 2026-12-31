import Sol.TcK512.GemmFragE
import Sol.TcK512.GemmOutTabG

/-! # The edge launch's output tables

Each of choice 0's 16 output writes (`wb`, four blocks of four) has, for each thread, the address of
C's cell at tile row `r`, column `cc` (`outPE`), its block's test compares row `64 cx + r` with `M`
and column `64 cy + 8 ⌊cc / 8⌋` with `N`, and its two halves are the sums of row `r` of A against
rows `cc` and `cc + 1` of B (`cellOK`, as for full tiles). The trace's epilogue tables are the
full-tile ones, so `cellOK` is reused. -/

namespace Sol.TcK512.GemmOutE
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.TcK512.GemmRunE Sol.TcK512.GemmGridE
open Sol.TcK512.GemmOutG (cellOK valVars)
open Sol.Tc.Poly (Poly pev eval sub add scale mul atom const)
open PtxSem.Symbolic.GridSoundVal (SymGlobalWrite)

/-- C's cell of tile row `r`, column `cc`: `pC + 2 (z M N + (64 cx + r) N + 64 cy + cc)`. -/
def outPE (r cc : Nat) : Poly :=
  add (scale 16 (atom 6)) (scale 2 (add (add (mul (atom 7) (mul mP nP))
    (mul (add (scale 64 (atom 0)) (const r)) nP)) (add (scale 64 (atom 1)) (const cc))))

/-- The tile's part of `outPE`. -/
def baseE : Poly :=
  add (scale 16 (atom 6)) (scale 2 (add (add (mul (atom 7) (mul mP nP))
    (mul (scale 64 (atom 0)) nP)) (scale 64 (atom 1))))

/-- The row and column a write polynomial names, read where `N = 128` and the other symbols are 0. -/
def decE (p : Poly) : Nat × Nat :=
  let v := (eval (fun j => if j = 10 then 15 else 0) (sub p baseE)).toNat
  (v / 256, v % 256 / 2)

/-- One write of block `b` for thread `t`. -/
def wOK (t b : Nat) (w : SymGlobalWrite) : Bool :=
  match valVars w.val, pev (CT t) w.addr, gCmp t (gsE.getD b .unknown) with
  | some ((s1, m1), (s2, m2)), some p, some ((X1, _), (X2, _)) =>
    let rc := decE p
    sub p (outPE rc.1 rc.2) == [] && decide (rc.1 < 64) && decide (rc.2 < 64) && rc.2 % 2 == 0 &&
      sub X2 (add (scale 64 (atom 0)) (const rc.1)) == [] &&
      sub X1 (add (scale 64 (atom 1)) (const (rc.2 / 8 * 8))) == [] &&
      cellOK t s1 m1 rc.1 rc.2 && cellOK t s2 m2 rc.1 (rc.2 + 1) &&
      decide (749 ≤ s1 ∧ s1 < 757 ∧ 2 ≤ m1 ∧ m1 < 6 ∧ 749 ≤ s2 ∧ s2 < 757 ∧ 2 ≤ m2 ∧ m2 < 6)
  | _, _, _ => false

/-- The output check for threads `[16 a, 16 a + 16)`. -/
def outPartE (a : Nat) : Bool :=
  (List.range' (16 * a) 16).all fun t => (List.range 4).all fun b => (wb.getD b []).all (wOK t b)

/-- The output cells, by block, write and thread, as `64 r + cc`. -/
def outCodesE : List Nat := (List.range 4).flatMap fun b => (wb.getD b []).flatMap fun w =>
  (List.range 128).map fun t => match pev (CT t) w.addr with
    | some p => 64 * (decE p).1 + (decE p).2
    | none => 0

def coverOKE : Bool := Sol.TcK512.GemmAddrG.msort 12 outCodesE == (List.range 2048).map fun x => 2 * x

end Sol.TcK512.GemmOutE
