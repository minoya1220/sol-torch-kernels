import Sol.Tc.Lit
import Sol.TcK512.GemmRunE
import Sol.Tc.CodedTrace

/-! # The GEMM's trace with literal tables, symbolic launch (as `Sol.Tc.GemmLit`)

The checker's tables (`TL`, `DL`) as literal values recorded from one run, the per-instruction
executor `iex` that uses them, and the trace's start `s0`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc

namespace Sol.TcK512.GemmRunE
open Sol.Tc
open Sol.TcK512.GemmRun (K block ps Rec)

set_option maxHeartbeats 0

-- The tables of one recording run, as one literal.
#lit recLE : List (Nat × SymTerm) × List ((Nat × Nat) × SymTerm) ×
    List ((Nat × Nat) × List SymTerm × List SymTerm × List SymTerm) ×
    List ((Nat × Nat) × SymTerm × SymTerm × Int) × List (Nat × SymTerm) × List (Nat × SymTerm × SymTerm) ×
    List ((Nat × Nat) × SymTerm × SymTerm × SymTerm) :=
  (recG.shfls, recG.T.ldm, recG.T.mma, recG.T.cpa, recG.T.ldv, recG.T.stw, cpaSG)

def shflsL := recLE.1
def ldmL := recLE.2.1
def mmaL := recLE.2.2.1
def cpaL := recLE.2.2.2.1
def ldvL := recLE.2.2.2.2.1
def stwL := recLE.2.2.2.2.2.1
def cpaSL := recLE.2.2.2.2.2.2

/-- The recorded tables. -/
def TL : TcCfg := { K := K, ldm := ldmL, mma := mmaL, cpa := cpaL, ldv := ldvL, stw := stwL }
/-- The recorded tables, with the zero-filled copies. -/
def TLS : TcCfgS := { toTcCfg := TL, cpaS := cpaSL }
/-- The recorded shuffle table. -/
def DL : ExecCfg := { packD := true, shfls := shflsL }

/-- One instruction of the trace: the proved executor with the recorded tables. -/
def iex (pr : PureRegs) (gi : GInstr) : Option PureExecResult :=
  pathExecTS 0 DL TLS block ps rmG decAllE pr (.instr gi)

/-- The trace's start: the body, the initial registers. -/
def s0 : TSt := ⟨[Sol.Tc.Gemm.body], initPureRegs0, false⟩

/-- `f` steps of the trace from `s` (`none` if it ends sooner). -/
def stepN : Nat → TSt → Option TSt
  | 0, s => some s
  | f + 1, s => match tstep iex decAllE s with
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
  | m + 1, s => s :: ckFrom m ((cstepN Sol.Tc.Gemm.body iex decAllE stretch s).getD s)

set_option maxRecDepth 100000 in
-- The trace's states at steps 0, 200, ..., 3000, recorded from one run.
#lit cksE : List CSt := ckFrom 28 cs0

/-- The recorded state at step `200 j`. -/
def ck (j : Nat) : CSt := cksE.getD j cs0

/-- A register's term, if it is a constant. -/
def cstOf (t : SymTerm) : Option Int :=
  match t with
  | .const z => some z
  | _ => none

/-- What the invariant needs of a place in the trace: its instruction's site plus one (`0` if the
head is not an instruction) and the instruction's occurrence (by the loop's key register); its
continuation by places; and the constant values, where they are constants, of the loop's key
register `%r668` and of `%r664`, which starts it. -/
def ginfo (c : CSt) : (Nat × Nat) × List Frame × Option Int × Option Int :=
  (match c.fr with
    | f :: _ => match f.dec Sol.Tc.Gemm.body with
      | some (.instr gi) => (gi.site + 1, (occOf K c.regs gi.site).getD 0)
      | _ => (0, 0)
    | [] => (0, 0),
   c.fr, cstOf (c.regs.get B32 668), cstOf (c.regs.get B32 664))

/-- The infos of `m` states from `s`. -/
def tabFrom : Nat → CSt → List ((Nat × Nat) × List Frame × Option Int × Option Int)
  | 0, _ => []
  | m + 1, s => ginfo s :: match ctstep Sol.Tc.Gemm.body iex decAllE s with
    | some (s', _) => tabFrom m s'
    | none => []

set_option maxRecDepth 100000 in
-- The trace's end state and the per-stretch tables, recorded from one run.
#lit cEndLE : CSt := (cstepN Sol.Tc.Gemm.body iex decAllE 111 (ck 27)).getD cs0

set_option maxRecDepth 100000 in
#lit tabsE : List (List ((Nat × Nat) × List Frame × Option Int × Option Int)) := (List.range 28).map fun j => tabFrom (if j = 27 then 111 else 200) (ck j)

/-- The table of stretch `j`. -/
def tab (j : Nat) : List ((Nat × Nat) × List Frame × Option Int × Option Int) := tabsE.getD j []

end Sol.TcK512.GemmRunE
