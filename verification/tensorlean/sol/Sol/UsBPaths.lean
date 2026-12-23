import Sol.UsBNodes
import Sol.AddSymPaths
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StmtCert

/-! # The 16-bit strided one-input kernel's paths

As for the contiguous one-input kernel (`UnSymPaths.lean`): each path is a run of `pathExec` with a
decision table for the branch guards it meets. -/

namespace Sol.UsB
open N

def block : Dim3 := ⟨256, 1, 1⟩
def ps : List ParamSpec :=
  [(0, .w64, true), (8, .w64, true), (16, .w32, true), (20, .w32, true), (24, .w32, true),
   (28, .w32, true), (32, .w32, true), (36, .w32, true), (40, .w32, true)]

/-- The 8 element guards of the tail path, element `j` first. -/
def tailGs : List SymTerm := [n78, n83, n88, n93, n98, n104, n110, n116]

def exitTbl : List (SymTerm × Bool) := [(n6, true)]
def vecTbl : List (SymTerm × Bool) := [(n6, false), (n47, false)]
def tailTbl (m : Nat) : List (SymTerm × Bool) :=
  [(n6, false), (n47, true)] ++ (List.range 8).map fun j => (tailGs.getD j n6, decide (m ≤ j))

/-- The window count is the parameter at offset 20. -/
def runWith (bd : Stmt) (tbl : List (SymTerm × Bool)) : Option PureExecResult :=
  pathExec block ps (nzRewrite 20) (AddSym.mkDec tbl) initPureRegs0 bd

/-- What the generic proof needs from one 16-bit strided one-input kernel `bd` whose stored values are
`ut` of each input element: its 10 paths give the recorded writes, reads, store bases and no leftover
guards, and it has no cluster-collective or async instructions. -/
structure PathsOk (bd : Stmt) (ut : SymTerm → SymTerm) (pt : SymTerm → SymTerm → SymTerm) : Prop where
  exit : AddSym.checkRun (runWith bd exitTbl) exitW exitR exitB exitG = true
  vec : AddSym.checkRun (runWith bd vecTbl) (vecW pt) vecR vecB vecG = true
  tail0 : AddSym.checkRun (runWith bd (tailTbl 0)) ((tail7W ut).take 0) (tail7R.take 0) [] [] = true
  tail1 : AddSym.checkRun (runWith bd (tailTbl 1)) ((tail7W ut).take 1) (tail7R.take 1) [] [] = true
  tail2 : AddSym.checkRun (runWith bd (tailTbl 2)) ((tail7W ut).take 2) (tail7R.take 2) [] [] = true
  tail3 : AddSym.checkRun (runWith bd (tailTbl 3)) ((tail7W ut).take 3) (tail7R.take 3) [] [] = true
  tail4 : AddSym.checkRun (runWith bd (tailTbl 4)) ((tail7W ut).take 4) (tail7R.take 4) [] [] = true
  tail5 : AddSym.checkRun (runWith bd (tailTbl 5)) ((tail7W ut).take 5) (tail7R.take 5) [] [] = true
  tail6 : AddSym.checkRun (runWith bd (tailTbl 6)) ((tail7W ut).take 6) (tail7R.take 6) [] [] = true
  tail7 : AddSym.checkRun (runWith bd (tailTbl 7)) ((tail7W ut).take 7) (tail7R.take 7) [] [] = true
  nc : PtxSem.Symbolic.Reconstruct.StepVal.stmtIsNoCollAsync bd = true

end Sol.UsB
