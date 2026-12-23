import Sol.T16Nodes
import Sol.AddConc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StmtCert

/-! # The bf16 and fp16 three-input kernels' paths, symbolic shapes

Each path is a run of `pathExec` with a decision table for the branch guards it meets; the Lean
kernel checks that each run's writes, reads, store bases and leftover guards are the recorded
ones (`N.vecW` etc.). -/

namespace Sol.T16
open N Sol.AddConc

def block : Dim3 := ⟨256, 1, 1⟩
def ps : List ParamSpec :=
  [(0, .w64, true), (8, .w64, true), (16, .w64, true), (24, .w64, true), (32, .w32, true), (36, .w32, true),
   (40, .w32, true), (44, .w32, true), (48, .w32, true), (52, .w32, true), (56, .w32, true), (60, .w32, true)]

def mkDec (tbl : List (SymTerm × Bool)) (g : SymTerm) : Option Bool :=
  (tbl.find? (fun p => teq p.1 g)).map (·.2)

/-- The 8 element guards of the tail path, element `j` first. -/
def tailGs : List SymTerm := [n93, n98, n103, n108, n113, n119, n125, n131]

def exitTbl : List (SymTerm × Bool) := [(n6, true)]
def vecTbl : List (SymTerm × Bool) := [(n6, false), (n47, false), (n57, false), (n65, false), (n73, false)]
def tailTbl (m : Nat) : List (SymTerm × Bool) :=
  [(n6, false), (n47, true)] ++ (List.range 8).map fun j => (tailGs.getD j n6, decide (m ≤ j))

def runWith (bd : Stmt) (tbl : List (SymTerm × Bool)) : Option PureExecResult :=
  pathExec block ps (nzRewrite 36) (mkDec tbl) initPureRegs0 bd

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

/-- What the generic proof needs from one kernel `bd` whose stored values are `ut` of two 16-bit input
elements and `vt` of two 32-bit input pairs: its 10 paths
(exit, full vector window, tails of 0 to 7 elements) give the recorded writes, reads, store bases
and no leftover guards, and it has no cluster-collective or async instructions. Each field is
checked by `decide` for a concrete kernel. -/
structure PathsOk (bd : Stmt) (ut vt : SymTerm → SymTerm → SymTerm → SymTerm) : Prop where
  exit : checkRun (runWith bd exitTbl) exitW exitR exitB exitG = true
  vec : checkRun (runWith bd vecTbl) (vecW ut vt) vecR vecB vecG = true
  tail0 : checkRun (runWith bd (tailTbl 0)) tail0W tail0R tail0B tail0G = true
  tail1 : checkRun (runWith bd (tailTbl 1)) (tail1W ut vt) tail1R tail1B tail1G = true
  tail2 : checkRun (runWith bd (tailTbl 2)) (tail2W ut vt) tail2R tail2B tail2G = true
  tail3 : checkRun (runWith bd (tailTbl 3)) (tail3W ut vt) tail3R tail3B tail3G = true
  tail4 : checkRun (runWith bd (tailTbl 4)) (tail4W ut vt) tail4R tail4B tail4G = true
  tail5 : checkRun (runWith bd (tailTbl 5)) (tail5W ut vt) tail5R tail5B tail5G = true
  tail6 : checkRun (runWith bd (tailTbl 6)) (tail6W ut vt) tail6R tail6B tail6G = true
  tail7 : checkRun (runWith bd (tailTbl 7)) (tail7W ut vt) tail7R tail7B tail7G = true
  nc : PtxSem.Symbolic.Reconstruct.StepVal.stmtIsNoCollAsync bd = true

end Sol.T16
