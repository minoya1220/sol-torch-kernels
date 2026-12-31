import Sol.TcAnyM.EventG
import Sol.TcAnyM.EventLit
import Sol.TcAnyM.DrainLit
import Sol.Tc.Lit

/-! # The recorded runs' instruction keys, as literals -/

namespace Sol.TcAnyM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG



set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
#lit fw16 : List (Nat × Kd × Nat × Option Nat) := evOfG iex (decS 16) 4134 0 cs0
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
#lit fwD9 : List (Nat × Kd × Nat × Option Nat) := evOfG (iexL stw9) (decS 9) 2032 0 Sol.TcAnyS.K.s4134
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
#lit fwD10 : List (Nat × Kd × Nat × Option Nat) := evOfG (iexL stw10) (decS 10) 2610 0 Sol.TcAnyS.K.s4134
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
#lit fwD11 : List (Nat × Kd × Nat × Option Nat) := evOfG (iexL stw11) (decS 11) 3188 0 Sol.TcAnyS.K.s4134

end Sol.TcAnyM

