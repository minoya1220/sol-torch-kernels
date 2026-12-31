import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f16_09 : evWG iex (decS 16) 200 1800 (ck 9) (fwIn fw16 1800 2000) (ck 10) = true := by
  decide +kernel

end Sol.TcAnyM
