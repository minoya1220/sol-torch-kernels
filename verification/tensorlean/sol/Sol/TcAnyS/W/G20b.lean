import Sol.TcAnyS.TCong
import Sol.TcAnyS.W.Base
/-! Kernel check: the K guards met in the 134 steps from step 4000 to step 4134. -/
namespace Sol.TcAnyS.K
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem guards_20b : (match guardsTo 134 (ck 20) s4134 with
    | some L => L.all fun e => decide (e.2 ≤ 6)
    | none => false) = true := by
  decide +kernel
end Sol.TcAnyS.K
