import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f16_20 : evWG iex (decS 16) 134 4000 (ck 20) (fwIn fw16 4000 4134) s4134 = true := by
  decide +kernel

end Sol.TcAnyM
