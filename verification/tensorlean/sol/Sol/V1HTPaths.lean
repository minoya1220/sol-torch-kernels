import Sol.V1HTNodes
import Sol.F32Paths
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StmtCert

/-! # The vector-width-1 16-bit kernel's paths

Three paths: the thread has no row (`t ≥ T`), its element is in the row (`0 ≤ r < n`), or it is not.
Each is a run of `pathExec` with a decision table for the branch guards it meets. -/

namespace Sol.V1HT
open N

def block : Dim3 := ⟨256, 1, 1⟩
def ps : List ParamSpec :=
  [(0, .w64, true), (8, .w64, true), (16, .w64, true), (24, .w64, true), (32, .w32, true),
   (36, .w32, true), (40, .w32, true), (44, .w32, true), (48, .w32, true), (52, .w32, true),
   (56, .w32, true), (60, .w32, true)]

def exitTbl : List (SymTerm × Bool) := [(n6, true)]
def workTbl : List (SymTerm × Bool) := [(n6, false), (n19, false)]
def skipTbl : List (SymTerm × Bool) := [(n6, false), (n19, true)]

/-- The window count is the parameter at offset 36. -/
def runWith (bd : Stmt) (tbl : List (SymTerm × Bool)) : Option PureExecResult :=
  pathExec block ps (nzRewrite 36) (F32.mkDec tbl) initPureRegs0 bd

/-- What the generic proof needs from one vector-width-1 16-bit kernel `bd` whose stored value is `u`
of the three input elements: its 3 paths give the recorded writes and reads, no store bases and no
leftover guards, and it has no cluster-collective or async instructions. -/
structure PathsOk (bd : Stmt) (u : SymTerm → SymTerm → SymTerm → SymTerm) : Prop where
  exit : F32.checkRun (runWith bd exitTbl) [] [] [] [] = true
  work : F32.checkRun (runWith bd workTbl) (workW u) workR [] [] = true
  skip : F32.checkRun (runWith bd skipTbl) [] [] [] [] = true
  nc : PtxSem.Symbolic.Reconstruct.StepVal.stmtIsNoCollAsync bd = true

end Sol.V1HT
