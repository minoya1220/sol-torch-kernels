import Sol.TcAnyM.CVq.CQ10_0
import Sol.TcAnyM.CVq.CQ10_1
import Sol.TcAnyM.CVq.CQ10_2
import Sol.TcAnyM.CVq.CQ10_3
import Sol.TcAnyM.CVR

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem cqj10 : cq10_0 ++ (cq10_1 ++ (cq10_2 ++ (cq10_3 ++ []))) = codes10 := by decide +kernel

theorem codes10_eq : codesOf 10 = codes10 := by
  have e := codesOf_split 10
  rw [cq10_0_eq, cq10_1_eq, cq10_2_eq, cq10_3_eq] at e
  exact e.trans cqj10

set_option maxRecDepth 100000 in
theorem cr10_0 : coverRows codes10 0 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cr10_1 : coverRows codes10 8 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cr10_2 : coverRows codes10 16 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cr10_3 : coverRows codes10 24 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cr10_4 : coverRows codes10 32 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cr10_5 : coverRows codes10 40 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cr10_6 : coverRows codes10 48 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cr10_7 : coverRows codes10 56 8 = true := by decide +kernel

theorem cov10 : coverOK codes10 = true := by
  apply cover_of_rows
  intro b hb
  interval_cases b
  · exact cr10_0
  · exact cr10_1
  · exact cr10_2
  · exact cr10_3
  · exact cr10_4
  · exact cr10_5
  · exact cr10_6
  · exact cr10_7

end Sol.TcAnyM.ThreadM
