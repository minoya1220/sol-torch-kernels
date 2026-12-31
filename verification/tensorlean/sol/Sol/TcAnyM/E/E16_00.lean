import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e16_00 : evW iex (decS 16) 200 0 (ck 0) (evIn ev16 0 200) (ck 1) = true := by
  decide +kernel

end Sol.TcAnyM
