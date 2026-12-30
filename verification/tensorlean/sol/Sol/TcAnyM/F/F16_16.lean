import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f16_16 : evWG iex (decS 16) 200 3200 (ck 16) (fwIn fw16 3200 3400) (ck 17) = true := by
  decide +kernel

end Sol.TcAnyM
