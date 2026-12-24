import Sol.Tc.Lit
import Sol.Tc.GemmRun
import Sol.Tc.CodedTrace

/-! # The GEMM's trace with literal tables

The checker's tables (`TL`, `DL`) as literal values recorded from one run, the per-instruction
executor `iex` that uses them, and the trace's start `s0`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc

namespace Sol.Tc.GemmRun

set_option maxHeartbeats 0

-- The tables of one recording run, as one literal.
#lit recL : List (Nat × SymTerm) × List ((Nat × Nat) × SymTerm) ×
    List ((Nat × Nat) × List SymTerm × List SymTerm × List SymTerm) ×
    List ((Nat × Nat) × SymTerm × SymTerm × Int) × List (Nat × SymTerm) × List (Nat × SymTerm × SymTerm) :=
  (rec0.shfls, rec0.T.ldm, rec0.T.mma, rec0.T.cpa, rec0.T.ldv, rec0.T.stw)

def shflsL := recL.1
def ldmL := recL.2.1
def mmaL := recL.2.2.1
def cpaL := recL.2.2.2.1
def ldvL := recL.2.2.2.2.1
def stwL := recL.2.2.2.2.2

/-- The recorded tables. -/
def TL : TcCfg := { K := K, ldm := ldmL, mma := mmaL, cpa := cpaL, ldv := ldvL, stw := stwL }
/-- The recorded shuffle table. -/
def DL : ExecCfg := { packD := true, shfls := shflsL }

/-- One instruction of the trace: the proved executor with the recorded tables. -/
def iex (pr : PureRegs) (gi : GInstr) : Option PureExecResult :=
  pathExecT 0 DL TL block ps rmR decAll pr (.instr gi)

/-- The trace's start: the body, the initial registers. -/
def s0 : TSt := ⟨[Sol.Tc.Gemm.body], initPureRegs0, false⟩

/-- `f` steps of the trace from `s` (`none` if it ends sooner). -/
def stepN : Nat → TSt → Option TSt
  | 0, s => some s
  | f + 1, s => match tstep iex decAll s with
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
  | m + 1, s => s :: ckFrom m ((cstepN Sol.Tc.Gemm.body iex decAll stretch s).getD s)

set_option maxRecDepth 100000 in
-- The trace's states at steps 0, 200, ..., 3200, recorded from one run.
#lit cks : List CSt := ckFrom 17 cs0

/-- The recorded state at step `200 j`. -/
def ck (j : Nat) : CSt := cks.getD j cs0

end Sol.Tc.GemmRun
