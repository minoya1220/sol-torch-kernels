import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e16_16 : evW iex (decS 16) 200 3200 (ck 16) (evIn ev16 3200 3400) (ck 17) = true := by
  decide +kernel

end Sol.TcAnyM
