import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e16_03 : evW iex (decS 16) 200 600 (ck 3) (evIn ev16 600 800) (ck 4) = true := by
  decide +kernel

end Sol.TcAnyM
