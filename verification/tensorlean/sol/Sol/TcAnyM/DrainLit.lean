import Sol.TcAnyM.DrainM
import Sol.TcAnyM.StwLit
import Sol.TcAnyS.W.Base

/-! # The drains' checkpoints

From trip 5 (`s4134`), the trace for `T0` tiles (9, 10 or 11) with its own store table runs to its
exit. Its states every 100 steps, and the exit, recorded as literals. -/

namespace Sol.TcAnyM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG

/-- States every `100` steps from `c` while a whole stretch of 100 steps runs. -/
def ckDrain (s : List (Nat × SymTerm × SymTerm)) (T0 : Nat) : Nat → CSt → List CSt
  | 0, c => [c]
  | f + 1, c =>
    if c.exited then [c] else
    match cstepN Sol.Tc.Gemm.body (iexL s) (decS T0) 100 c with
    | some c' => c :: ckDrain s T0 f c'
    | none => [c]

/-- The steps from `c` to the exit, and the exit state. -/
def toExit (s : List (Nat × SymTerm × SymTerm)) (T0 : Nat) : Nat → Nat → CSt → Nat × CSt
  | 0, n, c => (n, c)
  | f + 1, n, c =>
    if c.exited then (n, c) else
    match ctstep Sol.Tc.Gemm.body (iexL s) (decS T0) c with
    | some (c', _) => toExit s T0 f (n + 1) c'
    | none => (n, c)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
#lit ckD9 : List CSt := ckDrain stw9 9 60 Sol.TcAnyS.K.s4134
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
#lit endD9 : Nat × CSt := toExit stw9 9 200 0 (ckD9.getLastD Sol.TcAnyS.K.s4134)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
#lit ckD10 : List CSt := ckDrain stw10 10 60 Sol.TcAnyS.K.s4134
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
#lit endD10 : Nat × CSt := toExit stw10 10 200 0 (ckD10.getLastD Sol.TcAnyS.K.s4134)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
#lit ckD11 : List CSt := ckDrain stw11 11 60 Sol.TcAnyS.K.s4134
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
#lit endD11 : Nat × CSt := toExit stw11 11 200 0 (ckD11.getLastD Sol.TcAnyS.K.s4134)

end Sol.TcAnyM
