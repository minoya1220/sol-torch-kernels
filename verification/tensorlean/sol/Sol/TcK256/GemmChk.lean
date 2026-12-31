import Sol.Tc.GemmKernelG
import Sol.TcK256.GemmTr00
import Sol.TcK256.GemmTr01
import Sol.TcK256.GemmTr02
import Sol.TcK256.GemmTr03
import Sol.TcK256.GemmTr04
import Sol.TcK256.GemmTr05
import Sol.TcK256.GemmTr06
import Sol.TcK256.GemmTr07
import Sol.TcK256.GemmTr08
import Sol.TcK256.GemmTr09
import Sol.TcK256.GemmTr10
import Sol.TcK256.GemmTr11
import Sol.TcK256.GemmTr12
import Sol.TcK256.GemmTr13
import Sol.TcK256.GemmTr14
import Sol.TcK256.GemmTr15
import Sol.TcK256.GemmTr16

/-! # The kernel checks at K = 256 -/

open Sol.Tc

namespace Sol.TcK256

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
instance : Checks := gemm_checks (by kcases; exacts [stretch_00, stretch_01, stretch_02, stretch_03, stretch_04, stretch_05, stretch_06, stretch_07, stretch_08, stretch_09, stretch_10, stretch_11, stretch_12, stretch_13, stretch_14, stretch_15]) stretch_16

end Sol.TcK256
