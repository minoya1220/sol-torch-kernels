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
instance : ChecksE := gemm_checksE (by kcases; exacts [stretchE_00, stretchE_01, stretchE_02, stretchE_03, stretchE_04, stretchE_05, stretchE_06, stretchE_07, stretchE_08, stretchE_09, stretchE_10, stretchE_11, stretchE_12, stretchE_13, stretchE_14, stretchE_15, stretchE_16, stretchE_17, stretchE_18, stretchE_19, stretchE_20, stretchE_21, stretchE_22, stretchE_23, stretchE_24, stretchE_25, stretchE_26]) stretchE_27

end Sol.TcK512
