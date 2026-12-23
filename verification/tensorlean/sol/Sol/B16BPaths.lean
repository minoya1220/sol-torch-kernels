import Sol.B16BNodes
import Sol.AddSymPaths
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StmtCert

/-! # The 16-bit kernel's paths, second input broadcast along the row

As for the two-input kernel (`AddSymPaths.lean`): each path is a run of `pathExec` with a decision
table for the branch guards it meets. -/

namespace Sol.B16B
open N

def block : Dim3 := ⟨256, 1, 1⟩
def ps : List ParamSpec :=
  [(0, .w64, true), (8, .w64, true), (16, .w64, true), (24, .w32, true), (28, .w32, true),
   (32, .w32, true), (36, .w32, true), (40, .w32, true), (44, .w32, true), (48, .w32, true)]

/-- The 8 element guards of the tail path, element `j` first. -/
def tailGs : List SymTerm := [n76, n81, n86, n91, n96, n102, n108, n114]

def exitTbl : List (SymTerm × Bool) := [(n6, true)]
def vecTbl : List (SymTerm × Bool) := [(n6, false), (n47, false), (n57, false)]
def tailTbl (m : Nat) : List (SymTerm × Bool) :=
  [(n6, false), (n47, true)] ++ (List.range 8).map fun j => (tailGs.getD j n6, decide (m ≤ j))

/-- The window count is the parameter at offset 28. -/
def runWith (bd : Stmt) (tbl : List (SymTerm × Bool)) : Option PureExecResult :=
  pathExec block ps (nzRewrite 28) (AddSym.mkDec tbl) initPureRegs0 bd

/-- What the generic proof needs from one 16-bit kernel `bd` with a broadcast second input, whose
stored values are `ut` of the first input's element and the row's second-input element (`vf j` of
the first input's 32-bit cell `j` in the vector path): its 10 paths give the recorded writes, reads,
store bases and no leftover guards, and it has no cluster-collective or async instructions. -/
structure PathsOk (bd : Stmt) (ut : SymTerm → SymTerm → SymTerm) (vf : Nat → SymTerm → SymTerm → SymTerm) : Prop where
  exit : AddSym.checkRun (runWith bd exitTbl) exitW exitR exitB exitG = true
  vec : AddSym.checkRun (runWith bd vecTbl) (vecW vf) vecR vecB vecG = true
  tail0 : AddSym.checkRun (runWith bd (tailTbl 0)) ((tailW ut).take 0) (tailR.take 0) [] [] = true
  tail1 : AddSym.checkRun (runWith bd (tailTbl 1)) ((tailW ut).take 1) (tailR.take 2) [] [] = true
  tail2 : AddSym.checkRun (runWith bd (tailTbl 2)) ((tailW ut).take 2) (tailR.take 4) [] [] = true
  tail3 : AddSym.checkRun (runWith bd (tailTbl 3)) ((tailW ut).take 3) (tailR.take 6) [] [] = true
  tail4 : AddSym.checkRun (runWith bd (tailTbl 4)) ((tailW ut).take 4) (tailR.take 8) [] [] = true
  tail5 : AddSym.checkRun (runWith bd (tailTbl 5)) ((tailW ut).take 5) (tailR.take 10) [] [] = true
  tail6 : AddSym.checkRun (runWith bd (tailTbl 6)) ((tailW ut).take 6) (tailR.take 12) [] [] = true
  tail7 : AddSym.checkRun (runWith bd (tailTbl 7)) ((tailW ut).take 7) (tailR.take 14) [] [] = true
  nc : PtxSem.Symbolic.Reconstruct.StepVal.stmtIsNoCollAsync bd = true

end Sol.B16B
