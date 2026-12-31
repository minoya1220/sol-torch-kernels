import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f16_00 : evWG iex (decS 16) 200 0 (ck 0) (fwIn fw16 0 200) (ck 1) = true := by
  decide +kernel

end Sol.TcAnyM
