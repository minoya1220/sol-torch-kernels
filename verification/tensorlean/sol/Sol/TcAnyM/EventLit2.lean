import Sol.TcAnyM.EventM2
import Sol.TcAnyM.EventLit
import Sol.TcAnyM.DrainLit
import Sol.Tc.Lit

/-! # The recorded runs' warp loads and multiplies, as literals -/

namespace Sol.TcAnyM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG



set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
#lit ew16 : List (Nat × Kd) := evOf2 iex (decS 16) 4134 0 cs0
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
#lit ewD9 : List (Nat × Kd) := evOf2 (iexL stw9) (decS 9) 2032 0 Sol.TcAnyS.K.s4134
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
#lit ewD10 : List (Nat × Kd) := evOf2 (iexL stw10) (decS 10) 2610 0 Sol.TcAnyS.K.s4134
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
#lit ewD11 : List (Nat × Kd) := evOf2 (iexL stw11) (decS 11) 3188 0 Sol.TcAnyS.K.s4134

end Sol.TcAnyM

