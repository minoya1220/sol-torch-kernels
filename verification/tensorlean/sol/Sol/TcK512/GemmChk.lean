import Sol.Tc.GemmKernelG
import Sol.TcK512.GemmTr00
import Sol.TcK512.GemmTr01
import Sol.TcK512.GemmTr02
import Sol.TcK512.GemmTr03
import Sol.TcK512.GemmTr04
import Sol.TcK512.GemmTr05
import Sol.TcK512.GemmTr06
import Sol.TcK512.GemmTr07
import Sol.TcK512.GemmTr08
import Sol.TcK512.GemmTr09
import Sol.TcK512.GemmTr10
import Sol.TcK512.GemmTr11
import Sol.TcK512.GemmTr12
import Sol.TcK512.GemmTr13
import Sol.TcK512.GemmTr14
import Sol.TcK512.GemmTr15
import Sol.TcK512.GemmTr16
import Sol.TcK512.GemmTr17
import Sol.TcK512.GemmTr18
import Sol.TcK512.GemmTr19
import Sol.TcK512.GemmTr20
import Sol.TcK512.GemmTr21
import Sol.TcK512.GemmTr22
import Sol.TcK512.GemmTr23
import Sol.TcK512.GemmTr24
import Sol.TcK512.GemmTr25
import Sol.TcK512.GemmTr26
import Sol.TcK512.GemmTr27

/-! # The kernel checks at K = 512 -/

open Sol.Tc

namespace Sol.TcK512

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
instance : Checks := gemm_checks (by kcases; exacts [stretch_00, stretch_01, stretch_02, stretch_03, stretch_04, stretch_05, stretch_06, stretch_07, stretch_08, stretch_09, stretch_10, stretch_11, stretch_12, stretch_13, stretch_14, stretch_15, stretch_16, stretch_17, stretch_18, stretch_19, stretch_20, stretch_21, stretch_22, stretch_23, stretch_24, stretch_25, stretch_26]) stretch_27

end Sol.TcK512
