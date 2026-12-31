import Sol.Tc.GemmKernelE
import Sol.TcK256.GemmTrE00
import Sol.TcK256.GemmTrE01
import Sol.TcK256.GemmTrE02
import Sol.TcK256.GemmTrE03
import Sol.TcK256.GemmTrE04
import Sol.TcK256.GemmTrE05
import Sol.TcK256.GemmTrE06
import Sol.TcK256.GemmTrE07
import Sol.TcK256.GemmTrE08
import Sol.TcK256.GemmTrE09
import Sol.TcK256.GemmTrE10
import Sol.TcK256.GemmTrE11
import Sol.TcK256.GemmTrE12
import Sol.TcK256.GemmTrE13
import Sol.TcK256.GemmTrE14
import Sol.TcK256.GemmTrE15

/-! # The kernel checks for the edge tiles at K = 256 -/

open Sol.Tc

namespace Sol.TcK256

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
instance : ChecksE := gemm_checksE (by kcases; exacts [stretchE_00, stretchE_01, stretchE_02, stretchE_03, stretchE_04, stretchE_05, stretchE_06, stretchE_07, stretchE_08, stretchE_09, stretchE_10, stretchE_11, stretchE_12, stretchE_13, stretchE_14]) stretchE_15

end Sol.TcK256
