import Sol.Tc.Lit
import Sol.TcKS.GemmLitG

/-! # The result-store tables of the drains for 9, 10 and 11 tiles

From the trip-2 state, the trace for `T0` tiles runs to its exit; each `st.shared` it meets is listed
with its address and value. Recorded once as literals. -/

namespace Sol.TcAnyM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG

/-- The executor that lets every `st.shared` through, registers unchanged. -/
def iexRec (pr : PureRegs) (gi : GInstr) : Option PureExecResult :=
  match gi.instr with
  | .st .shared _ _ _ _ => some ⟨pr, [], [], [], [], false⟩
  | _ => iex pr gi

/-- The stores met in `n` steps from `c`, for `T0` tiles. -/
def recStw (T0 : Nat) : Nat → CSt → List (Nat × SymTerm × SymTerm) → List (Nat × SymTerm × SymTerm)
  | 0, _, acc => acc.reverse
  | n + 1, c, acc =>
    if c.exited then acc.reverse else
    let acc := match c.fr with
      | f :: _ => match f.dec Sol.Tc.Gemm.body with
        | some (.instr gi) => match gi.guard, gi.instr with
          | none, .st .shared _ _ x v => (gi.site, c.regs.addr x, c.regs.opnd v) :: acc
          | _, _ => acc
        | _ => acc
      | [] => acc
    match ctstep Sol.Tc.Gemm.body iexRec (decS T0) c with
    | some (c', _) => recStw T0 n c' acc
    | none => acc.reverse

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
#lit stw9 : List (Nat × SymTerm × SymTerm) := recStw 9 8000 (ck 12) []
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
#lit stw10 : List (Nat × SymTerm × SymTerm) := recStw 10 8000 (ck 12) []
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
#lit stw11 : List (Nat × SymTerm × SymTerm) := recStw 11 8000 (ck 12) []

end Sol.TcAnyM
