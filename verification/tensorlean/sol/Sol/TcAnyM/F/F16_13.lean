import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f16_13 : evWG iex (decS 16) 200 2600 (ck 13) (fwIn fw16 2600 2800) (ck 14) = true := by
  decide +kernel

end Sol.TcAnyM
