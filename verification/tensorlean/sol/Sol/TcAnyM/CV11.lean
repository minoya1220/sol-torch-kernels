import Sol.TcAnyM.CVq.CQ11_0
import Sol.TcAnyM.CVq.CQ11_1
import Sol.TcAnyM.CVq.CQ11_2
import Sol.TcAnyM.CVq.CQ11_3
import Sol.TcAnyM.CVR

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem cqj11 : cq11_0 ++ (cq11_1 ++ (cq11_2 ++ (cq11_3 ++ []))) = codes11 := by decide +kernel

theorem codes11_eq : codesOf 11 = codes11 := by
  have e := codesOf_split 11
  rw [cq11_0_eq, cq11_1_eq, cq11_2_eq, cq11_3_eq] at e
  exact e.trans cqj11

set_option maxRecDepth 100000 in
theorem cr11_0 : coverRows codes11 0 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cr11_1 : coverRows codes11 8 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cr11_2 : coverRows codes11 16 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cr11_3 : coverRows codes11 24 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cr11_4 : coverRows codes11 32 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cr11_5 : coverRows codes11 40 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cr11_6 : coverRows codes11 48 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cr11_7 : coverRows codes11 56 8 = true := by decide +kernel

theorem cov11 : coverOK codes11 = true := by
  apply cover_of_rows
  intro b hb
  interval_cases b
  · exact cr11_0
  · exact cr11_1
  · exact cr11_2
  · exact cr11_3
  · exact cr11_4
  · exact cr11_5
  · exact cr11_6
  · exact cr11_7

end Sol.TcAnyM.ThreadM
