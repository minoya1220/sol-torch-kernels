import Sol.AddSymNodes
import Sol.AddConc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StmtCert

/-! # The add kernel's paths, symbolic shapes

Each path is a run of `pathExec` with a decision table for the branch guards it meets; the Lean
kernel checks that each run's writes, reads, store bases and leftover guards are the recorded
ones (`N.vecW` etc.). -/

namespace Sol.AddSym
open N Sol.AddConc

def block : Dim3 := ⟨256, 1, 1⟩
def ps : List ParamSpec :=
  [(0, .w64, true), (8, .w64, true), (16, .w64, true), (24, .w32, true), (28, .w32, true),
   (32, .w32, true), (36, .w32, true), (40, .w32, true), (44, .w32, true), (48, .w32, true)]

def mkDec (tbl : List (SymTerm × Bool)) (g : SymTerm) : Option Bool :=
  (tbl.find? (fun p => teq p.1 g)).map (·.2)

/-- The 8 element guards of the tail path, element `j` first. -/
def tailGs : List SymTerm := [n82, n87, n92, n97, n102, n108, n114, n120]

def exitTbl : List (SymTerm × Bool) := [(n6, true)]
def vecTbl : List (SymTerm × Bool) := [(n6, false), (n47, false), (n57, false), (n65, false)]
def tailTbl (m : Nat) : List (SymTerm × Bool) :=
  [(n6, false), (n47, true)] ++ (List.range 8).map fun j => (tailGs.getD j n6, decide (m ≤ j))

def runWith (tbl : List (SymTerm × Bool)) : Option PureExecResult :=
  pathExec block ps (nzRewrite 28) (mkDec tbl) initPureRegs0 Sol.AddBf16.body

def rEq (x y : SymGlobalRead) : Bool := teq x.guard y.guard && teq x.addr y.addr && decide (x.width = y.width)
def bEq (x y : SymStvBase) : Bool := teq x.addr y.addr && decide (x.width = y.width) && decide (x.len = y.len)

def lEq {α : Type} (e : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => e x y && lEq e xs ys
  | _, _ => false

theorem eq_of_lEq {α : Type} {e : α → α → Bool} (he : ∀ {x y}, e x y = true → x = y) :
    ∀ {xs ys : List α}, lEq e xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [lEq, Bool.and_eq_true] at h
    rw [he h.1, eq_of_lEq he h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [lEq] at h

theorem eq_of_rEq {x y : SymGlobalRead} (h : rEq x y = true) : x = y := by
  simp only [rEq, Bool.and_eq_true, decide_eq_true_eq] at h
  cases x; cases y; simp only at h
  rw [eq_of_teq h.1.1, eq_of_teq h.1.2, h.2]

theorem eq_of_bEq {x y : SymStvBase} (h : bEq x y = true) : x = y := by
  simp only [bEq, Bool.and_eq_true, decide_eq_true_eq] at h
  cases x; cases y; simp only at h
  rw [eq_of_teq h.1.1, h.1.2, h.2]

def checkRun (r : Option PureExecResult) (W : List SymGlobalWrite) (R : List SymGlobalRead)
    (B : List SymStvBase) (G : List SymTerm) : Bool :=
  match r with
  | some r => wsEq r.writes W && lEq rEq r.reads R && lEq bEq r.stvBases B && lEq teq r.iteGuards G
  | none => false

theorem of_checkRun {r : Option PureExecResult} {W R B G}
    (h : checkRun r W R B G = true) :
    ∃ x, r = some x ∧ x.writes = W ∧ x.reads = R ∧ x.stvBases = B ∧ x.iteGuards = G := by
  unfold checkRun at h
  split at h
  · rename_i x
    simp only [Bool.and_eq_true] at h
    exact ⟨x, rfl, eq_of_wsEq h.1.1.1, eq_of_lEq eq_of_rEq h.1.1.2, eq_of_lEq eq_of_bEq h.1.2,
      eq_of_lEq eq_of_teq h.2⟩
  · cases h

set_option maxRecDepth 100000 in
theorem chk_exit : checkRun (runWith exitTbl) exitW exitR exitB exitG = true := by decide
set_option maxRecDepth 100000 in
theorem chk_vec : checkRun (runWith vecTbl) vecW vecR vecB vecG = true := by decide

set_option maxRecDepth 100000 in
theorem chk_tail0 : checkRun (runWith (tailTbl 0)) tail0W tail0R tail0B tail0G = true := by decide
set_option maxRecDepth 100000 in
theorem chk_tail1 : checkRun (runWith (tailTbl 1)) tail1W tail1R tail1B tail1G = true := by decide
set_option maxRecDepth 100000 in
theorem chk_tail2 : checkRun (runWith (tailTbl 2)) tail2W tail2R tail2B tail2G = true := by decide
set_option maxRecDepth 100000 in
theorem chk_tail3 : checkRun (runWith (tailTbl 3)) tail3W tail3R tail3B tail3G = true := by decide
set_option maxRecDepth 100000 in
theorem chk_tail4 : checkRun (runWith (tailTbl 4)) tail4W tail4R tail4B tail4G = true := by decide
set_option maxRecDepth 100000 in
theorem chk_tail5 : checkRun (runWith (tailTbl 5)) tail5W tail5R tail5B tail5G = true := by decide
set_option maxRecDepth 100000 in
theorem chk_tail6 : checkRun (runWith (tailTbl 6)) tail6W tail6R tail6B tail6G = true := by decide
set_option maxRecDepth 100000 in
theorem chk_tail7 : checkRun (runWith (tailTbl 7)) tail7W tail7R tail7B tail7G = true := by decide

end Sol.AddSym
