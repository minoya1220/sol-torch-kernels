import Sol.TcAnyM.KeyM

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
theorem chkKD11_6 : (List.range' 3120 68).all (fun j => fwD11.lookup j == keyF 11 (4134 + j)) = true := by
  decide +kernel

end Sol.TcAnyM
