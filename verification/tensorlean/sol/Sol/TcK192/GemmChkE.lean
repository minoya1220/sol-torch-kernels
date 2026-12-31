import Sol.Tc.GemmKernelE
import Sol.TcK192.GemmTrE00
import Sol.TcK192.GemmTrE01
import Sol.TcK192.GemmTrE02
import Sol.TcK192.GemmTrE03
import Sol.TcK192.GemmTrE04
import Sol.TcK192.GemmTrE05
import Sol.TcK192.GemmTrE06
import Sol.TcK192.GemmTrE07
import Sol.TcK192.GemmTrE08
import Sol.TcK192.GemmTrE09
import Sol.TcK192.GemmTrE10
import Sol.TcK192.GemmTrE11
import Sol.TcK192.GemmTrE12
import Sol.TcK192.GemmTrE13

/-! # The kernel checks for the edge tiles at K = 192 -/

open Sol.Tc

namespace Sol.TcK192

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
instance : ChecksE := gemm_checksE (by kcases; exacts [stretchE_00, stretchE_01, stretchE_02, stretchE_03, stretchE_04, stretchE_05, stretchE_06, stretchE_07, stretchE_08, stretchE_09, stretchE_10, stretchE_11, stretchE_12]) stretchE_13

end Sol.TcK192
