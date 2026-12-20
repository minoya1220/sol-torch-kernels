import Sol.B16NNodes
import Sol.AddSymPaths
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StmtCert

/-! # The 16-bit two-input kernel's paths, first input strided and second contiguous

As for the contiguous one-input kernel (`UnSymPaths.lean`): each path is a run of `pathExec` with a
decision table for the branch guards it meets. -/

namespace Sol.B16N
open N

def block : Dim3 := ⟨256, 1, 1⟩
def ps : List ParamSpec :=
  [(0, .w64, true), (8, .w64, true), (16, .w64, true), (24, .w32, true), (28, .w32, true),
   (32, .w32, true), (36, .w32, true), (40, .w32, true), (44, .w32, true), (48, .w32, true),
   (52, .w32, true)]

/-- The 8 element guards of the tail path, element `j` first. -/
def tailGs : List SymTerm := [n89, n94, n99, n104, n109, n115, n121, n127]

def exitTbl : List (SymTerm × Bool) := [(n6, true)]
def vecTbl : List (SymTerm × Bool) := [(n6, false), (n47, false), (n57, false)]
def tailTbl (m : Nat) : List (SymTerm × Bool) :=
  [(n6, false), (n47, true)] ++ (List.range 8).map fun j => (tailGs.getD j n6, decide (m ≤ j))

/-- The window count is the parameter at offset 28. -/
def runWith (bd : Stmt) (tbl : List (SymTerm × Bool)) : Option PureExecResult :=
  pathExec block ps (nzRewrite 28) (AddSym.mkDec tbl) initPureRegs0 bd

/-- What the generic proof needs from one 16-bit two-input kernel `bd` with the first input strided
and the second contiguous, whose stored values are `bt` of each pair of input elements (tail windows) and
`vt` of the first input's 32-bit cell and the second input's two elements behind each 32-bit store (full
windows): its 10 paths give the recorded writes, reads, store bases and no leftover
guards, and it has no cluster-collective or async instructions. -/
structure PathsOk (bd : Stmt) (bt : SymTerm → SymTerm → SymTerm)
    (vt : SymTerm → SymTerm → SymTerm → SymTerm) : Prop where
  exit : AddSym.checkRun (runWith bd exitTbl) exitW exitR exitB exitG = true
  vec : AddSym.checkRun (runWith bd vecTbl) (vecW vt) vecR vecB vecG = true
  tail0 : AddSym.checkRun (runWith bd (tailTbl 0)) ((tail7W bt).take 0) (tail7R.take 0) [] [] = true
  tail1 : AddSym.checkRun (runWith bd (tailTbl 1)) ((tail7W bt).take 1) (tail7R.take 2) [] [] = true
  tail2 : AddSym.checkRun (runWith bd (tailTbl 2)) ((tail7W bt).take 2) (tail7R.take 4) [] [] = true
  tail3 : AddSym.checkRun (runWith bd (tailTbl 3)) ((tail7W bt).take 3) (tail7R.take 6) [] [] = true
  tail4 : AddSym.checkRun (runWith bd (tailTbl 4)) ((tail7W bt).take 4) (tail7R.take 8) [] [] = true
  tail5 : AddSym.checkRun (runWith bd (tailTbl 5)) ((tail7W bt).take 5) (tail7R.take 10) [] [] = true
  tail6 : AddSym.checkRun (runWith bd (tailTbl 6)) ((tail7W bt).take 6) (tail7R.take 12) [] [] = true
  tail7 : AddSym.checkRun (runWith bd (tailTbl 7)) ((tail7W bt).take 7) (tail7R.take 14) [] [] = true
  nc : PtxSem.Symbolic.Reconstruct.StepVal.stmtIsNoCollAsync bd = true

end Sol.B16N
