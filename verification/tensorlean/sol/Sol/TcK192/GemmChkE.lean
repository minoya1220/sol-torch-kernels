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
instance : ChecksE := gemm_checksE (by kcases; exacts [E.stretch_00, E.stretch_01, E.stretch_02, E.stretch_03, E.stretch_04, E.stretch_05, E.stretch_06, E.stretch_07, E.stretch_08, E.stretch_09, E.stretch_10, E.stretch_11, E.stretch_12]) E.stretch_13

end Sol.TcK192
