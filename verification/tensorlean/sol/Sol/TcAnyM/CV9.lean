import Sol.TcAnyM.CVq.CQ9_0
import Sol.TcAnyM.CVq.CQ9_1
import Sol.TcAnyM.CVq.CQ9_2
import Sol.TcAnyM.CVq.CQ9_3
import Sol.TcAnyM.CVR

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem cqj9 : cq9_0 ++ (cq9_1 ++ (cq9_2 ++ (cq9_3 ++ []))) = codes9 := by decide +kernel

theorem codes9_eq : codesOf 9 = codes9 := by
  have e := codesOf_split 9
  rw [cq9_0_eq, cq9_1_eq, cq9_2_eq, cq9_3_eq] at e
  exact e.trans cqj9

set_option maxRecDepth 100000 in
theorem cr9_0 : coverRows codes9 0 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cr9_1 : coverRows codes9 8 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cr9_2 : coverRows codes9 16 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cr9_3 : coverRows codes9 24 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cr9_4 : coverRows codes9 32 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cr9_5 : coverRows codes9 40 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cr9_6 : coverRows codes9 48 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cr9_7 : coverRows codes9 56 8 = true := by decide +kernel

theorem cov9 : coverOK codes9 = true := by
  apply cover_of_rows
  intro b hb
  interval_cases b
  · exact cr9_0
  · exact cr9_1
  · exact cr9_2
  · exact cr9_3
  · exact cr9_4
  · exact cr9_5
  · exact cr9_6
  · exact cr9_7

end Sol.TcAnyM.ThreadM
