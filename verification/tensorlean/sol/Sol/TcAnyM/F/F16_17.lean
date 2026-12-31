import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f16_17 : evWG iex (decS 16) 200 3400 (ck 17) (fwIn fw16 3400 3600) (ck 18) = true := by
  decide +kernel

end Sol.TcAnyM
