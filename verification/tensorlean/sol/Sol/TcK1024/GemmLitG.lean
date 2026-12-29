import Sol.Tc.Lit
import Sol.TcK1024.GemmRunG
import Sol.Tc.CodedTrace

/-! # The GEMM's trace with literal tables, symbolic launch (as `Sol.Tc.GemmLit`)

The checker's tables (`TL`, `DL`) as literal values recorded from one run, the per-instruction
executor `iex` that uses them, and the trace's start `s0`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc

namespace Sol.TcK1024.GemmRunG
open Sol.Tc
open Sol.TcK1024.GemmRun (K block ps Rec)

set_option maxHeartbeats 0

set_option maxRecDepth 200000 in
-- The tables of one recording run, as one literal.
#lit recLG : List (Nat × SymTerm) × List ((Nat × Nat) × SymTerm) ×
    List ((Nat × Nat) × List SymTerm × List SymTerm × List SymTerm) ×
    List ((Nat × Nat) × SymTerm × SymTerm × Int) × List (Nat × SymTerm) × List (Nat × SymTerm × SymTerm) :=
  (recG.shfls, recG.T.ldm, recG.T.mma, recG.T.cpa, recG.T.ldv, recG.T.stw)

def shflsL := recLG.1
def ldmL := recLG.2.1
def mmaL := recLG.2.2.1
def cpaL := recLG.2.2.2.1
def ldvL := recLG.2.2.2.2.1
def stwL := recLG.2.2.2.2.2

/-- The recorded tables. -/
def TL : TcCfg := { K := K, ldm := ldmL, mma := mmaL, cpa := cpaL, ldv := ldvL, stw := stwL }
/-- The recorded shuffle table. -/
def DL : ExecCfg := { packD := true, shfls := shflsL }

/-- One instruction of the trace: the proved executor with the recorded tables. -/
def iex (pr : PureRegs) (gi : GInstr) : Option PureExecResult :=
  pathExecT 0 DL TL block ps rmG decAllG pr (.instr gi)

/-- The trace's start: the body, the initial registers. -/
def s0 : TSt := ⟨[Sol.Tc.Gemm.body], initPureRegs0, false⟩

/-- `f` steps of the trace from `s` (`none` if it ends sooner). -/
def stepN : Nat → TSt → Option TSt
  | 0, s => some s
  | f + 1, s => match tstep iex decAllG s with
    | some (s', _) => stepN f s'
    | none => none


deriving instance Lean.ToExpr for Sol.Tc.SymTc.CSt

/-- The coded trace's start: the whole body, the initial registers. -/
def cs0 : CSt := ⟨[.sub []], initPureRegs0, false⟩

/-- The length of a stretch the kernel checks at once. -/
def stretch : Nat := 200

/-- States every `stretch` steps from `s`, `m` of them. -/
def ckFrom : Nat → CSt → List CSt
  | 0, _ => []
  | m + 1, s => s :: ckFrom m ((cstepN Sol.Tc.Gemm.body iex decAllG stretch s).getD s)

set_option maxRecDepth 200000 in
-- The trace's states at steps 0, 200, ..., 3200, recorded from one run.
#lit cksG : List CSt := ckFrom 60 cs0

/-- The recorded state at step `200 j`. -/
def ck (j : Nat) : CSt := cksG.getD j cs0

end Sol.TcK1024.GemmRunG
