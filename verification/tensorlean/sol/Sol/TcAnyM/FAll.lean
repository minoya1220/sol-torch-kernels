import Sol.TcAnyM.F.F16_00
import Sol.TcAnyM.F.F16_01
import Sol.TcAnyM.F.F16_02
import Sol.TcAnyM.F.F16_03
import Sol.TcAnyM.F.F16_04
import Sol.TcAnyM.F.F16_05
import Sol.TcAnyM.F.F16_06
import Sol.TcAnyM.F.F16_07
import Sol.TcAnyM.F.F16_08
import Sol.TcAnyM.F.F16_09
import Sol.TcAnyM.F.F16_10
import Sol.TcAnyM.F.F16_11
import Sol.TcAnyM.F.F16_12
import Sol.TcAnyM.F.F16_13
import Sol.TcAnyM.F.F16_14
import Sol.TcAnyM.F.F16_15
import Sol.TcAnyM.F.F16_16
import Sol.TcAnyM.F.F16_17
import Sol.TcAnyM.F.F16_18
import Sol.TcAnyM.F.F16_19
import Sol.TcAnyM.F.F16_20
import Sol.TcAnyM.F.F9_00
import Sol.TcAnyM.F.F9_02
import Sol.TcAnyM.F.F9_04
import Sol.TcAnyM.F.F9_06
import Sol.TcAnyM.F.F9_08
import Sol.TcAnyM.F.F9_10
import Sol.TcAnyM.F.F9_12
import Sol.TcAnyM.F.F9_14
import Sol.TcAnyM.F.F9_16
import Sol.TcAnyM.F.F9_18
import Sol.TcAnyM.F.F9_end
import Sol.TcAnyM.F.F10_00
import Sol.TcAnyM.F.F10_02
import Sol.TcAnyM.F.F10_04
import Sol.TcAnyM.F.F10_06
import Sol.TcAnyM.F.F10_08
import Sol.TcAnyM.F.F10_10
import Sol.TcAnyM.F.F10_12
import Sol.TcAnyM.F.F10_14
import Sol.TcAnyM.F.F10_16
import Sol.TcAnyM.F.F10_18
import Sol.TcAnyM.F.F10_20
import Sol.TcAnyM.F.F10_22
import Sol.TcAnyM.F.F10_24
import Sol.TcAnyM.F.F10_25
import Sol.TcAnyM.F.F10_end
import Sol.TcAnyM.F.F11_00
import Sol.TcAnyM.F.F11_02
import Sol.TcAnyM.F.F11_04
import Sol.TcAnyM.F.F11_06
import Sol.TcAnyM.F.F11_08
import Sol.TcAnyM.F.F11_10
import Sol.TcAnyM.F.F11_12
import Sol.TcAnyM.F.F11_14
import Sol.TcAnyM.F.F11_16
import Sol.TcAnyM.F.F11_18
import Sol.TcAnyM.F.F11_20
import Sol.TcAnyM.F.F11_22
import Sol.TcAnyM.F.F11_24
import Sol.TcAnyM.F.F11_26
import Sol.TcAnyM.F.F11_28
import Sol.TcAnyM.F.F11_30
import Sol.TcAnyM.F.F11_end
import Sol.TcAnyM.FinalM

/-! # The recorded runs' instruction keys, kernel-checked: the 16-tile start and the three drains -/

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG Sol.Tc.SymTc

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem fwAll16 : ∃ L, evWG (iex) (decS 16) 4134 0 (ck 0) L (s4134) = true ∧ L = fw16 := by
  have h := evWG_append f16_00 (evWG_append f16_01 (evWG_append f16_02 (evWG_append f16_03 (evWG_append f16_04 (evWG_append f16_05 (evWG_append f16_06 (evWG_append f16_07 (evWG_append f16_08 (evWG_append f16_09 (evWG_append f16_10 (evWG_append f16_11 (evWG_append f16_12 (evWG_append f16_13 (evWG_append f16_14 (evWG_append f16_15 (evWG_append f16_16 (evWG_append f16_17 (evWG_append f16_18 (evWG_append f16_19 (f16_20))))))))))))))))))))
  rw [show 200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (134)))))))))))))))))))) = 4134 from rfl] at h
  refine ⟨_, h, ?_⟩
  decide +kernel

theorem fwAll9 : ∃ L, evWG (iexL stw9) (decS 9) 2032 0 (ckD9.getD 0 s4134) L (endD9.2) = true ∧ L = fwD9 := by
  have h := evWG_append f9_00 (evWG_append f9_02 (evWG_append f9_04 (evWG_append f9_06 (evWG_append f9_08 (evWG_append f9_10 (evWG_append f9_12 (evWG_append f9_14 (evWG_append f9_16 (evWG_append f9_18 (f9_end))))))))))
  rw [show 200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (32)))))))))) = 2032 from rfl] at h
  refine ⟨_, h, ?_⟩
  decide +kernel

theorem fwAll10 : ∃ L, evWG (iexL stw10) (decS 10) 2610 0 (ckD10.getD 0 s4134) L (endD10.2) = true ∧ L = fwD10 := by
  have h := evWG_append f10_00 (evWG_append f10_02 (evWG_append f10_04 (evWG_append f10_06 (evWG_append f10_08 (evWG_append f10_10 (evWG_append f10_12 (evWG_append f10_14 (evWG_append f10_16 (evWG_append f10_18 (evWG_append f10_20 (evWG_append f10_22 (evWG_append f10_24 (evWG_append f10_25 (f10_end))))))))))))))
  rw [show 200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (100 + (100 + (10)))))))))))))) = 2610 from rfl] at h
  refine ⟨_, h, ?_⟩
  decide +kernel

theorem fwAll11 : ∃ L, evWG (iexL stw11) (decS 11) 3188 0 (ckD11.getD 0 s4134) L (endD11.2) = true ∧ L = fwD11 := by
  have h := evWG_append f11_00 (evWG_append f11_02 (evWG_append f11_04 (evWG_append f11_06 (evWG_append f11_08 (evWG_append f11_10 (evWG_append f11_12 (evWG_append f11_14 (evWG_append f11_16 (evWG_append f11_18 (evWG_append f11_20 (evWG_append f11_22 (evWG_append f11_24 (evWG_append f11_26 (evWG_append f11_28 (evWG_append f11_30 (f11_end))))))))))))))))
  rw [show 200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (100 + (88)))))))))))))))) = 3188 from rfl] at h
  refine ⟨_, h, ?_⟩
  decide +kernel

end Sol.TcAnyM

