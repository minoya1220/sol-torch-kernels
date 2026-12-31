import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e16_09 : evW iex (decS 16) 200 1800 (ck 9) (evIn ev16 1800 2000) (ck 10) = true := by
  decide +kernel

end Sol.TcAnyM
