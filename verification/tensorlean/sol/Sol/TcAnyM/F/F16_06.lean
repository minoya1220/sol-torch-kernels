import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f16_06 : evWG iex (decS 16) 200 1200 (ck 6) (fwIn fw16 1200 1400) (ck 7) = true := by
  decide +kernel

end Sol.TcAnyM
