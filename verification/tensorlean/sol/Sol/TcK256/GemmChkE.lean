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
instance : ChecksE := gemm_checksE (by kcases; exacts [E.stretch_00, E.stretch_01, E.stretch_02, E.stretch_03, E.stretch_04, E.stretch_05, E.stretch_06, E.stretch_07, E.stretch_08, E.stretch_09, E.stretch_10, E.stretch_11, E.stretch_12, E.stretch_13, E.stretch_14]) E.stretch_15

end Sol.TcK256
