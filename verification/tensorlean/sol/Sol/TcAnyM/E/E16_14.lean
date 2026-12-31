import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e16_14 : evW iex (decS 16) 200 2800 (ck 14) (evIn ev16 2800 3000) (ck 15) = true := by
  decide +kernel

end Sol.TcAnyM
