import Sol.TcAnyM.WL.WL11_0_0
import Sol.TcAnyM.WL.WL11_0_1
import Sol.TcAnyM.WL.WL11_0_2
import Sol.TcAnyM.WL.WL11_0_3
import Sol.TcAnyM.WL.WL11_1_0
import Sol.TcAnyM.WL.WL11_1_1
import Sol.TcAnyM.WL.WL11_1_2
import Sol.TcAnyM.WL.WL11_1_3
import Sol.TcAnyM.WL.WL11_2_0
import Sol.TcAnyM.WL.WL11_2_1
import Sol.TcAnyM.WL.WL11_2_2
import Sol.TcAnyM.WL.WL11_2_3
import Sol.TcAnyM.WL.WL11_3_0
import Sol.TcAnyM.WL.WL11_3_1
import Sol.TcAnyM.WL.WL11_3_2
import Sol.TcAnyM.WL.WL11_3_3
import Sol.TcAnyM.WL.WL11_4_0
import Sol.TcAnyM.WL.WL11_4_1
import Sol.TcAnyM.WL.WL11_4_2
import Sol.TcAnyM.WL.WL11_4_3
import Sol.TcAnyM.WL.WL11_5_0
import Sol.TcAnyM.WL.WL11_5_1
import Sol.TcAnyM.WL.WL11_5_2
import Sol.TcAnyM.WL.WL11_5_3
import Sol.TcAnyM.WL.WL11_6_0
import Sol.TcAnyM.WL.WL11_6_1
import Sol.TcAnyM.WL.WL11_6_2
import Sol.TcAnyM.WL.WL11_6_3
import Sol.TcAnyM.WL.WL11_7_0
import Sol.TcAnyM.WL.WL11_7_1
import Sol.TcAnyM.WL.WL11_7_2
import Sol.TcAnyM.WL.WL11_7_3

namespace Sol.TcAnyM.ThreadM
open Sol.TcAnyS.K

theorem wl11 (a q : Nat) (ha : a < 8) (hq : q < 4) :
    walkL 11 (16 * a + 4 * q) 4 88 (ckD11.getD 31 s4134) = true := by
  interval_cases a <;> interval_cases q
  · exact wl11_0_0
  · exact wl11_0_1
  · exact wl11_0_2
  · exact wl11_0_3
  · exact wl11_1_0
  · exact wl11_1_1
  · exact wl11_1_2
  · exact wl11_1_3
  · exact wl11_2_0
  · exact wl11_2_1
  · exact wl11_2_2
  · exact wl11_2_3
  · exact wl11_3_0
  · exact wl11_3_1
  · exact wl11_3_2
  · exact wl11_3_3
  · exact wl11_4_0
  · exact wl11_4_1
  · exact wl11_4_2
  · exact wl11_4_3
  · exact wl11_5_0
  · exact wl11_5_1
  · exact wl11_5_2
  · exact wl11_5_3
  · exact wl11_6_0
  · exact wl11_6_1
  · exact wl11_6_2
  · exact wl11_6_3
  · exact wl11_7_0
  · exact wl11_7_1
  · exact wl11_7_2
  · exact wl11_7_3

end Sol.TcAnyM.ThreadM
