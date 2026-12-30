import Sol.TcAnyM.EventM
import Sol.TcAnyM.DrainLit
import Sol.Tc.Lit

/-! # The recorded runs' events, as literals -/

namespace Sol.TcAnyM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG

deriving instance Lean.ToExpr for Kd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
#lit ev16 : List (Nat × Kd) := evOf iex (decS 16) 4134 0 cs0
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
#lit evD9 : List (Nat × Kd) := evOf (iexL stw9) (decS 9) 2032 0 Sol.TcAnyS.K.s4134
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
#lit evD10 : List (Nat × Kd) := evOf (iexL stw10) (decS 10) 2610 0 Sol.TcAnyS.K.s4134
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
#lit evD11 : List (Nat × Kd) := evOf (iexL stw11) (decS 11) 3188 0 Sol.TcAnyS.K.s4134

/-- The events in `[lo, hi)`. -/
def evIn (ev : List (Nat × Kd)) (lo hi : Nat) : List (Nat × Kd) := ev.filter fun p => lo ≤ p.1 && p.1 < hi

end Sol.TcAnyM
