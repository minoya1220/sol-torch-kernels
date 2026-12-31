import Sol.TcK192.GemmLdTabG

/-! # The shuffle's site and place

The body has one shuffle site, and the trace reaches it only before the first barrier (checked by
the kernel). -/

namespace Sol.TcK192.GemmAddrG
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic Sol.TcK192.GemmRunG Sol.TcK192.GemmPosG Sol.TcK192.GemmInvG Sol.Tc.SymTc

/-- Every shuffle of the body is at `shflSite`. -/
def shflSiteOK : Bool := (Sol.Tc.Gemm.flat Sol.Tc.Gemm.body).all fun g => !isShfl g.instr || g.site == shflSite

theorem shflSiteOK_ok : shflSiteOK = true := by decide +kernel

/-- A place at the shuffle's site comes before the first barrier. -/
def shflPosR (a b : Nat) : Bool := ((List.range b).drop a).all fun k =>
  (tabAt k).1.1 != shflSite + 1 || decide (k < 312)

set_option maxRecDepth 100000 in
theorem shflPos_0 : shflPosR 0 1100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem shflPos_1 : shflPosR 1100 2200 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem shflPos_2 : shflPosR 2200 2698 = true := by decide +kernel

end Sol.TcK192.GemmAddrG
