import Sol.TcAnyM.WL.WL10_0_0
import Sol.TcAnyM.WL.WL10_0_1
import Sol.TcAnyM.WL.WL10_0_2
import Sol.TcAnyM.WL.WL10_0_3
import Sol.TcAnyM.WL.WL10_1_0
import Sol.TcAnyM.WL.WL10_1_1
import Sol.TcAnyM.WL.WL10_1_2
import Sol.TcAnyM.WL.WL10_1_3
import Sol.TcAnyM.WL.WL10_2_0
import Sol.TcAnyM.WL.WL10_2_1
import Sol.TcAnyM.WL.WL10_2_2
import Sol.TcAnyM.WL.WL10_2_3
import Sol.TcAnyM.WL.WL10_3_0
import Sol.TcAnyM.WL.WL10_3_1
import Sol.TcAnyM.WL.WL10_3_2
import Sol.TcAnyM.WL.WL10_3_3
import Sol.TcAnyM.WL.WL10_4_0
import Sol.TcAnyM.WL.WL10_4_1
import Sol.TcAnyM.WL.WL10_4_2
import Sol.TcAnyM.WL.WL10_4_3
import Sol.TcAnyM.WL.WL10_5_0
import Sol.TcAnyM.WL.WL10_5_1
import Sol.TcAnyM.WL.WL10_5_2
import Sol.TcAnyM.WL.WL10_5_3
import Sol.TcAnyM.WL.WL10_6_0
import Sol.TcAnyM.WL.WL10_6_1
import Sol.TcAnyM.WL.WL10_6_2
import Sol.TcAnyM.WL.WL10_6_3
import Sol.TcAnyM.WL.WL10_7_0
import Sol.TcAnyM.WL.WL10_7_1
import Sol.TcAnyM.WL.WL10_7_2
import Sol.TcAnyM.WL.WL10_7_3

namespace Sol.TcAnyM.ThreadM
open Sol.TcAnyS.K

theorem wl10 (a q : Nat) (ha : a < 8) (hq : q < 4) :
    walkL 10 (16 * a + 4 * q) 4 110 (ckD10.getD 25 s4134) = true := by
  interval_cases a <;> interval_cases q
  · exact wl10_0_0
  · exact wl10_0_1
  · exact wl10_0_2
  · exact wl10_0_3
  · exact wl10_1_0
  · exact wl10_1_1
  · exact wl10_1_2
  · exact wl10_1_3
  · exact wl10_2_0
  · exact wl10_2_1
  · exact wl10_2_2
  · exact wl10_2_3
  · exact wl10_3_0
  · exact wl10_3_1
  · exact wl10_3_2
  · exact wl10_3_3
  · exact wl10_4_0
  · exact wl10_4_1
  · exact wl10_4_2
  · exact wl10_4_3
  · exact wl10_5_0
  · exact wl10_5_1
  · exact wl10_5_2
  · exact wl10_5_3
  · exact wl10_6_0
  · exact wl10_6_1
  · exact wl10_6_2
  · exact wl10_6_3
  · exact wl10_7_0
  · exact wl10_7_1
  · exact wl10_7_2
  · exact wl10_7_3

end Sol.TcAnyM.ThreadM
