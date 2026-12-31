import Sol.Tc.GemmKernelE
import Sol.TcK512.GemmTrE00
import Sol.TcK512.GemmTrE01
import Sol.TcK512.GemmTrE02
import Sol.TcK512.GemmTrE03
import Sol.TcK512.GemmTrE04
import Sol.TcK512.GemmTrE05
import Sol.TcK512.GemmTrE06
import Sol.TcK512.GemmTrE07
import Sol.TcK512.GemmTrE08
import Sol.TcK512.GemmTrE09
import Sol.TcK512.GemmTrE10
import Sol.TcK512.GemmTrE11
import Sol.TcK512.GemmTrE12
import Sol.TcK512.GemmTrE13
import Sol.TcK512.GemmTrE14
import Sol.TcK512.GemmTrE15
import Sol.TcK512.GemmTrE16
import Sol.TcK512.GemmTrE17
import Sol.TcK512.GemmTrE18
import Sol.TcK512.GemmTrE19
import Sol.TcK512.GemmTrE20
import Sol.TcK512.GemmTrE21
import Sol.TcK512.GemmTrE22
import Sol.TcK512.GemmTrE23
import Sol.TcK512.GemmTrE24
import Sol.TcK512.GemmTrE25
import Sol.TcK512.GemmTrE26
import Sol.TcK512.GemmTrE27

/-! # The kernel checks for the edge tiles at K = 512 -/

open Sol.Tc

namespace Sol.TcK512

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
instance : ChecksE := gemm_checksE (by kcases; exacts [E.stretch_00, E.stretch_01, E.stretch_02, E.stretch_03, E.stretch_04, E.stretch_05, E.stretch_06, E.stretch_07, E.stretch_08, E.stretch_09, E.stretch_10, E.stretch_11, E.stretch_12, E.stretch_13, E.stretch_14, E.stretch_15, E.stretch_16, E.stretch_17, E.stretch_18, E.stretch_19, E.stretch_20, E.stretch_21, E.stretch_22, E.stretch_23, E.stretch_24, E.stretch_25, E.stretch_26]) E.stretch_27

end Sol.TcK512
