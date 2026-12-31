import Sol.TcAnyM.WL.WL9_0_0
import Sol.TcAnyM.WL.WL9_0_1
import Sol.TcAnyM.WL.WL9_0_2
import Sol.TcAnyM.WL.WL9_0_3
import Sol.TcAnyM.WL.WL9_1_0
import Sol.TcAnyM.WL.WL9_1_1
import Sol.TcAnyM.WL.WL9_1_2
import Sol.TcAnyM.WL.WL9_1_3
import Sol.TcAnyM.WL.WL9_2_0
import Sol.TcAnyM.WL.WL9_2_1
import Sol.TcAnyM.WL.WL9_2_2
import Sol.TcAnyM.WL.WL9_2_3
import Sol.TcAnyM.WL.WL9_3_0
import Sol.TcAnyM.WL.WL9_3_1
import Sol.TcAnyM.WL.WL9_3_2
import Sol.TcAnyM.WL.WL9_3_3
import Sol.TcAnyM.WL.WL9_4_0
import Sol.TcAnyM.WL.WL9_4_1
import Sol.TcAnyM.WL.WL9_4_2
import Sol.TcAnyM.WL.WL9_4_3
import Sol.TcAnyM.WL.WL9_5_0
import Sol.TcAnyM.WL.WL9_5_1
import Sol.TcAnyM.WL.WL9_5_2
import Sol.TcAnyM.WL.WL9_5_3
import Sol.TcAnyM.WL.WL9_6_0
import Sol.TcAnyM.WL.WL9_6_1
import Sol.TcAnyM.WL.WL9_6_2
import Sol.TcAnyM.WL.WL9_6_3
import Sol.TcAnyM.WL.WL9_7_0
import Sol.TcAnyM.WL.WL9_7_1
import Sol.TcAnyM.WL.WL9_7_2
import Sol.TcAnyM.WL.WL9_7_3

namespace Sol.TcAnyM.ThreadM
open Sol.TcAnyS.K

theorem wl9 (a q : Nat) (ha : a < 8) (hq : q < 4) :
    walkL 9 (16 * a + 4 * q) 4 132 (ckD9.getD 19 s4134) = true := by
  interval_cases a <;> interval_cases q
  · exact wl9_0_0
  · exact wl9_0_1
  · exact wl9_0_2
  · exact wl9_0_3
  · exact wl9_1_0
  · exact wl9_1_1
  · exact wl9_1_2
  · exact wl9_1_3
  · exact wl9_2_0
  · exact wl9_2_1
  · exact wl9_2_2
  · exact wl9_2_3
  · exact wl9_3_0
  · exact wl9_3_1
  · exact wl9_3_2
  · exact wl9_3_3
  · exact wl9_4_0
  · exact wl9_4_1
  · exact wl9_4_2
  · exact wl9_4_3
  · exact wl9_5_0
  · exact wl9_5_1
  · exact wl9_5_2
  · exact wl9_5_3
  · exact wl9_6_0
  · exact wl9_6_1
  · exact wl9_6_2
  · exact wl9_6_3
  · exact wl9_7_0
  · exact wl9_7_1
  · exact wl9_7_2
  · exact wl9_7_3

end Sol.TcAnyM.ThreadM
