import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e16_01 : evW iex (decS 16) 200 200 (ck 1) (evIn ev16 200 400) (ck 2) = true := by
  decide +kernel

end Sol.TcAnyM
