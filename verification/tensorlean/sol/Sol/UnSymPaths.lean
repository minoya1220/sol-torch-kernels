import Sol.UnSymNodes
import Sol.AddSymPaths
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StmtCert

/-! # The one-input kernel's paths

As for the add kernel (`AddSymPaths.lean`): each path is a run of `pathExec` with a decision table
for the branch guards it meets. -/

namespace Sol.UnSym
open N

def block : Dim3 := ⟨256, 1, 1⟩
def ps : List ParamSpec :=
  [(0, .w64, true), (8, .w64, true), (16, .w32, true), (20, .w32, true), (24, .w32, true),
   (28, .w32, true), (32, .w32, true), (36, .w32, true)]

/-- The 8 element guards of the tail path, element `j` first. -/
def tailGs : List SymTerm := [n71, n76, n81, n86, n91, n97, n103, n109]

def exitTbl : List (SymTerm × Bool) := [(n6, true)]
def vecTbl : List (SymTerm × Bool) := [(n6, false), (n47, false), (n57, false)]
def tailTbl (m : Nat) : List (SymTerm × Bool) :=
  [(n6, false), (n47, true)] ++ (List.range 8).map fun j => (tailGs.getD j n6, decide (m ≤ j))

/-- The window count is the parameter at offset 20. -/
def runWith (bd : Stmt) (tbl : List (SymTerm × Bool)) : Option PureExecResult :=
  pathExec block ps (nzRewrite 20) (AddSym.mkDec tbl) initPureRegs0 bd

/-- What the generic proof needs from one kernel `bd` whose stored values are `ut` of each 16-bit
input element and `vt` of each 32-bit input pair: its 10 paths give the recorded writes, reads,
store bases and no leftover guards, and it has no cluster-collective or async instructions. -/
structure PathsOk (bd : Stmt) (ut vt : SymTerm → SymTerm) : Prop where
  exit : AddSym.checkRun (runWith bd exitTbl) exitW exitR exitB exitG = true
  vec : AddSym.checkRun (runWith bd vecTbl) (vecW ut vt) vecR vecB vecG = true
  tail0 : AddSym.checkRun (runWith bd (tailTbl 0)) tail0W tail0R tail0B tail0G = true
  tail1 : AddSym.checkRun (runWith bd (tailTbl 1)) (tail1W ut vt) tail1R tail1B tail1G = true
  tail2 : AddSym.checkRun (runWith bd (tailTbl 2)) (tail2W ut vt) tail2R tail2B tail2G = true
  tail3 : AddSym.checkRun (runWith bd (tailTbl 3)) (tail3W ut vt) tail3R tail3B tail3G = true
  tail4 : AddSym.checkRun (runWith bd (tailTbl 4)) (tail4W ut vt) tail4R tail4B tail4G = true
  tail5 : AddSym.checkRun (runWith bd (tailTbl 5)) (tail5W ut vt) tail5R tail5B tail5G = true
  tail6 : AddSym.checkRun (runWith bd (tailTbl 6)) (tail6W ut vt) tail6R tail6B tail6G = true
  tail7 : AddSym.checkRun (runWith bd (tailTbl 7)) (tail7W ut vt) tail7R tail7B tail7G = true
  nc : PtxSem.Symbolic.Reconstruct.StepVal.stmtIsNoCollAsync bd = true

end Sol.UnSym
