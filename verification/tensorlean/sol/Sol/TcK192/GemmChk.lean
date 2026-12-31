import Sol.Tc.GemmKernelG
import Sol.TcK192.GemmTr00
import Sol.TcK192.GemmTr01
import Sol.TcK192.GemmTr02
import Sol.TcK192.GemmTr03
import Sol.TcK192.GemmTr04
import Sol.TcK192.GemmTr05
import Sol.TcK192.GemmTr06
import Sol.TcK192.GemmTr07
import Sol.TcK192.GemmTr08
import Sol.TcK192.GemmTr09
import Sol.TcK192.GemmTr10
import Sol.TcK192.GemmTr11
import Sol.TcK192.GemmTr12
import Sol.TcK192.GemmTr13

/-! # The kernel checks at K = 192 -/

open Sol.Tc

namespace Sol.TcK192

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
instance : Checks := gemm_checks (by kcases; exacts [stretch_00, stretch_01, stretch_02, stretch_03, stretch_04, stretch_05, stretch_06, stretch_07, stretch_08, stretch_09, stretch_10, stretch_11, stretch_12]) stretch_13

end Sol.TcK192
