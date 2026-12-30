import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e16_15 : evW iex (decS 16) 200 3000 (ck 15) (evIn ev16 3000 3200) (ck 16) = true := by
  decide +kernel

end Sol.TcAnyM
