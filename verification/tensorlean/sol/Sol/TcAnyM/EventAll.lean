import Sol.TcAnyM.E.E16_00
import Sol.TcAnyM.E.E16_01
import Sol.TcAnyM.E.E16_02
import Sol.TcAnyM.E.E16_03
import Sol.TcAnyM.E.E16_04
import Sol.TcAnyM.E.E16_05
import Sol.TcAnyM.E.E16_06
import Sol.TcAnyM.E.E16_07
import Sol.TcAnyM.E.E16_08
import Sol.TcAnyM.E.E16_09
import Sol.TcAnyM.E.E16_10
import Sol.TcAnyM.E.E16_11
import Sol.TcAnyM.E.E16_12
import Sol.TcAnyM.E.E16_13
import Sol.TcAnyM.E.E16_14
import Sol.TcAnyM.E.E16_15
import Sol.TcAnyM.E.E16_16
import Sol.TcAnyM.E.E16_17
import Sol.TcAnyM.E.E16_18
import Sol.TcAnyM.E.E16_19
import Sol.TcAnyM.E.E16_20
import Sol.TcAnyM.E.E9_00
import Sol.TcAnyM.E.E9_02
import Sol.TcAnyM.E.E9_04
import Sol.TcAnyM.E.E9_06
import Sol.TcAnyM.E.E9_08
import Sol.TcAnyM.E.E9_10
import Sol.TcAnyM.E.E9_12
import Sol.TcAnyM.E.E9_14
import Sol.TcAnyM.E.E9_16
import Sol.TcAnyM.E.E9_18
import Sol.TcAnyM.E.E9_end
import Sol.TcAnyM.E.E10_00
import Sol.TcAnyM.E.E10_02
import Sol.TcAnyM.E.E10_04
import Sol.TcAnyM.E.E10_06
import Sol.TcAnyM.E.E10_08
import Sol.TcAnyM.E.E10_10
import Sol.TcAnyM.E.E10_12
import Sol.TcAnyM.E.E10_14
import Sol.TcAnyM.E.E10_16
import Sol.TcAnyM.E.E10_18
import Sol.TcAnyM.E.E10_20
import Sol.TcAnyM.E.E10_22
import Sol.TcAnyM.E.E10_24
import Sol.TcAnyM.E.E10_25
import Sol.TcAnyM.E.E10_end
import Sol.TcAnyM.E.E11_00
import Sol.TcAnyM.E.E11_02
import Sol.TcAnyM.E.E11_04
import Sol.TcAnyM.E.E11_06
import Sol.TcAnyM.E.E11_08
import Sol.TcAnyM.E.E11_10
import Sol.TcAnyM.E.E11_12
import Sol.TcAnyM.E.E11_14
import Sol.TcAnyM.E.E11_16
import Sol.TcAnyM.E.E11_18
import Sol.TcAnyM.E.E11_20
import Sol.TcAnyM.E.E11_22
import Sol.TcAnyM.E.E11_24
import Sol.TcAnyM.E.E11_26
import Sol.TcAnyM.E.E11_28
import Sol.TcAnyM.E.E11_30
import Sol.TcAnyM.E.E11_end
import Sol.TcAnyM.FinalM

/-! # The recorded runs' events, kernel-checked: the 16-tile start and the three drains -/

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG Sol.Tc.SymTc

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The event list of the drain for `T0` tiles. -/
def evDOf : Nat → List (Nat × Kd)
  | 9 => evD9
  | 10 => evD10
  | _ => evD11

theorem evAll16 : ∃ L, evW (iex) (decS 16) 4134 0 (ck 0) L (s4134) = true ∧ L = ev16 := by
  have h := evW_append e16_00 (evW_append e16_01 (evW_append e16_02 (evW_append e16_03 (evW_append e16_04 (evW_append e16_05 (evW_append e16_06 (evW_append e16_07 (evW_append e16_08 (evW_append e16_09 (evW_append e16_10 (evW_append e16_11 (evW_append e16_12 (evW_append e16_13 (evW_append e16_14 (evW_append e16_15 (evW_append e16_16 (evW_append e16_17 (evW_append e16_18 (evW_append e16_19 (e16_20))))))))))))))))))))
  rw [show 200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (134)))))))))))))))))))) = 4134 from rfl] at h
  refine ⟨_, h, ?_⟩
  decide +kernel

theorem evAll9 : ∃ L, evW (iexL stw9) (decS 9) 2032 0 (ckD9.getD 0 s4134) L (endD9.2) = true ∧ L = evD9 := by
  have h := evW_append e9_00 (evW_append e9_02 (evW_append e9_04 (evW_append e9_06 (evW_append e9_08 (evW_append e9_10 (evW_append e9_12 (evW_append e9_14 (evW_append e9_16 (evW_append e9_18 (e9_end))))))))))
  rw [show 200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (32)))))))))) = 2032 from rfl] at h
  refine ⟨_, h, ?_⟩
  decide +kernel

theorem evAll10 : ∃ L, evW (iexL stw10) (decS 10) 2610 0 (ckD10.getD 0 s4134) L (endD10.2) = true ∧ L = evD10 := by
  have h := evW_append e10_00 (evW_append e10_02 (evW_append e10_04 (evW_append e10_06 (evW_append e10_08 (evW_append e10_10 (evW_append e10_12 (evW_append e10_14 (evW_append e10_16 (evW_append e10_18 (evW_append e10_20 (evW_append e10_22 (evW_append e10_24 (evW_append e10_25 (e10_end))))))))))))))
  rw [show 200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (100 + (100 + (10)))))))))))))) = 2610 from rfl] at h
  refine ⟨_, h, ?_⟩
  decide +kernel

theorem evAll11 : ∃ L, evW (iexL stw11) (decS 11) 3188 0 (ckD11.getD 0 s4134) L (endD11.2) = true ∧ L = evD11 := by
  have h := evW_append e11_00 (evW_append e11_02 (evW_append e11_04 (evW_append e11_06 (evW_append e11_08 (evW_append e11_10 (evW_append e11_12 (evW_append e11_14 (evW_append e11_16 (evW_append e11_18 (evW_append e11_20 (evW_append e11_22 (evW_append e11_24 (evW_append e11_26 (evW_append e11_28 (evW_append e11_30 (e11_end))))))))))))))))
  rw [show 200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (100 + (88)))))))))))))))) = 3188 from rfl] at h
  refine ⟨_, h, ?_⟩
  decide +kernel

end Sol.TcAnyM
