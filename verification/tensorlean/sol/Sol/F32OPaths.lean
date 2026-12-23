import Sol.F32ONodes
import Sol.F32Paths
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StmtCert

/-! # The fp32 two-input kernel's paths, two outer dimensions

As for the one-outer-dimension kernel (`F32Paths.lean`): each path is a run of `pathExec` with a
decision table for the branch guards it meets. Both the window count (offset 28) and the first outer
size (offset 36) are divisors, rewritten by `nzRewrite2`. -/

namespace Sol.F32O
open N

def block : Dim3 := ⟨256, 1, 1⟩
def ps : List ParamSpec :=
  [(0, .w64, true), (8, .w64, true), (16, .w64, true), (24, .w32, true), (28, .w32, true),
   (32, .w32, true), (36, .w32, true), (40, .w32, true), (44, .w32, true), (48, .w32, true),
   (52, .w32, true), (56, .w32, true), (60, .w32, true), (64, .w32, true)]

/-- The 4 element guards of the tail path, element `j` first. -/
def tailGs : List SymTerm := [n86, n91, n96, n102]

def exitTbl : List (SymTerm × Bool) := [(n6, true)]
def vecTbl : List (SymTerm × Bool) := [(n6, false), (n53, false), (n65, false), (n75, false)]
def tailTbl (m : Nat) : List (SymTerm × Bool) :=
  [(n6, false), (n53, true)] ++ (List.range 4).map fun j => (tailGs.getD j n6, decide (m ≤ j))

def runWith (bd : Stmt) (tbl : List (SymTerm × Bool)) : Option PureExecResult :=
  pathExec block ps (nzRewrite2 28 36) (F32.mkDec tbl) initPureRegs0 bd

/-- What the generic proof needs from one fp32 two-input kernel `bd` with two outer dimensions whose
stored value is `ut` of each pair of input elements: its 6 paths give the recorded writes, reads, store
bases and no leftover guards, and it has no cluster-collective or async instructions. -/
structure PathsOk (bd : Stmt) (ut : SymTerm → SymTerm → SymTerm) : Prop where
  exit : F32.checkRun (runWith bd exitTbl) exitW exitR exitB exitG = true
  vec : F32.checkRun (runWith bd vecTbl) (vecW ut) vecR vecB vecG = true
  tail0 : F32.checkRun (runWith bd (tailTbl 0)) ((tailW ut).take 0) (tailR.take 0) [] [] = true
  tail1 : F32.checkRun (runWith bd (tailTbl 1)) ((tailW ut).take 1) (tailR.take 2) [] [] = true
  tail2 : F32.checkRun (runWith bd (tailTbl 2)) ((tailW ut).take 2) (tailR.take 4) [] [] = true
  tail3 : F32.checkRun (runWith bd (tailTbl 3)) ((tailW ut).take 3) (tailR.take 6) [] [] = true
  nc : PtxSem.Symbolic.Reconstruct.StepVal.stmtIsNoCollAsync bd = true

end Sol.F32O
