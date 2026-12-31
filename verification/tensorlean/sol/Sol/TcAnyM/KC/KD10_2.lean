import Sol.TcAnyM.KeyM

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
theorem chkKD10_2 : (List.range' 1040 520).all (fun j => fwD10.lookup j == keyF 10 (4134 + j)) = true := by
  decide +kernel

end Sol.TcAnyM
