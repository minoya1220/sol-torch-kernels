import Sol.TcAnyM.KeyM

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.TcKS.GemmRunG

theorem fw16_nodup : (fw16.map (·.1)).Nodup := by decide +kernel
theorem fwD9_nodup : (fwD9.map (·.1)).Nodup := by decide +kernel
theorem fwD10_nodup : (fwD10.map (·.1)).Nodup := by decide +kernel
theorem fwD11_nodup : (fwD11.map (·.1)).Nodup := by decide +kernel

end Sol.TcAnyM
