import Sol.TcAnyM.D.D9_00
import Sol.TcAnyM.D.D9_01
import Sol.TcAnyM.D.D9_02
import Sol.TcAnyM.D.D9_03
import Sol.TcAnyM.D.D9_04
import Sol.TcAnyM.D.D9_05
import Sol.TcAnyM.D.D9_06
import Sol.TcAnyM.D.D9_07
import Sol.TcAnyM.D.D9_08
import Sol.TcAnyM.D.D9_09
import Sol.TcAnyM.D.D9_10
import Sol.TcAnyM.D.D9_11
import Sol.TcAnyM.D.D9_12
import Sol.TcAnyM.D.D9_13
import Sol.TcAnyM.D.D9_14
import Sol.TcAnyM.D.D9_15
import Sol.TcAnyM.D.D9_16
import Sol.TcAnyM.D.D9_17
import Sol.TcAnyM.D.D9_18
import Sol.TcAnyM.D.D9_19
import Sol.TcAnyM.D.D9_end
import Sol.TcAnyM.D.D10_00
import Sol.TcAnyM.D.D10_01
import Sol.TcAnyM.D.D10_02
import Sol.TcAnyM.D.D10_03
import Sol.TcAnyM.D.D10_04
import Sol.TcAnyM.D.D10_05
import Sol.TcAnyM.D.D10_06
import Sol.TcAnyM.D.D10_07
import Sol.TcAnyM.D.D10_08
import Sol.TcAnyM.D.D10_09
import Sol.TcAnyM.D.D10_10
import Sol.TcAnyM.D.D10_11
import Sol.TcAnyM.D.D10_12
import Sol.TcAnyM.D.D10_13
import Sol.TcAnyM.D.D10_14
import Sol.TcAnyM.D.D10_15
import Sol.TcAnyM.D.D10_16
import Sol.TcAnyM.D.D10_17
import Sol.TcAnyM.D.D10_18
import Sol.TcAnyM.D.D10_19
import Sol.TcAnyM.D.D10_20
import Sol.TcAnyM.D.D10_21
import Sol.TcAnyM.D.D10_22
import Sol.TcAnyM.D.D10_23
import Sol.TcAnyM.D.D10_24
import Sol.TcAnyM.D.D10_25
import Sol.TcAnyM.D.D10_end
import Sol.TcAnyM.D.D11_00
import Sol.TcAnyM.D.D11_01
import Sol.TcAnyM.D.D11_02
import Sol.TcAnyM.D.D11_03
import Sol.TcAnyM.D.D11_04
import Sol.TcAnyM.D.D11_05
import Sol.TcAnyM.D.D11_06
import Sol.TcAnyM.D.D11_07
import Sol.TcAnyM.D.D11_08
import Sol.TcAnyM.D.D11_09
import Sol.TcAnyM.D.D11_10
import Sol.TcAnyM.D.D11_11
import Sol.TcAnyM.D.D11_12
import Sol.TcAnyM.D.D11_13
import Sol.TcAnyM.D.D11_14
import Sol.TcAnyM.D.D11_15
import Sol.TcAnyM.D.D11_16
import Sol.TcAnyM.D.D11_17
import Sol.TcAnyM.D.D11_18
import Sol.TcAnyM.D.D11_19
import Sol.TcAnyM.D.D11_20
import Sol.TcAnyM.D.D11_21
import Sol.TcAnyM.D.D11_22
import Sol.TcAnyM.D.D11_23
import Sol.TcAnyM.D.D11_24
import Sol.TcAnyM.D.D11_25
import Sol.TcAnyM.D.D11_26
import Sol.TcAnyM.D.D11_27
import Sol.TcAnyM.D.D11_28
import Sol.TcAnyM.D.D11_29
import Sol.TcAnyM.D.D11_30
import Sol.TcAnyM.D.D11_end

/-! # The three drains, each one checked run from trip 5 to the exit -/

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.Tc.SymTc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ckD9_head : ckD9.getD 0 s4134 = s4134 := cstEq_eq (by decide +kernel)

theorem drainW9 : walkDM stw9 9 2032 s4134 endD9.2 = true := by
  rw [← ckD9_head]
  have h := walkDM_append d9_00 (walkDM_append d9_01 (walkDM_append d9_02 (walkDM_append d9_03 (walkDM_append d9_04 (walkDM_append d9_05 (walkDM_append d9_06 (walkDM_append d9_07 (walkDM_append d9_08 (walkDM_append d9_09 (walkDM_append d9_10 (walkDM_append d9_11 (walkDM_append d9_12 (walkDM_append d9_13 (walkDM_append d9_14 (walkDM_append d9_15 (walkDM_append d9_16 (walkDM_append d9_17 (walkDM_append d9_18 (walkDM_append d9_19 (d9_end))))))))))))))))))))
  rw [show 100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (32)))))))))))))))))))) = 2032 from rfl] at h
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ckD10_head : ckD10.getD 0 s4134 = s4134 := cstEq_eq (by decide +kernel)

theorem drainW10 : walkDM stw10 10 2610 s4134 endD10.2 = true := by
  rw [← ckD10_head]
  have h := walkDM_append d10_00 (walkDM_append d10_01 (walkDM_append d10_02 (walkDM_append d10_03 (walkDM_append d10_04 (walkDM_append d10_05 (walkDM_append d10_06 (walkDM_append d10_07 (walkDM_append d10_08 (walkDM_append d10_09 (walkDM_append d10_10 (walkDM_append d10_11 (walkDM_append d10_12 (walkDM_append d10_13 (walkDM_append d10_14 (walkDM_append d10_15 (walkDM_append d10_16 (walkDM_append d10_17 (walkDM_append d10_18 (walkDM_append d10_19 (walkDM_append d10_20 (walkDM_append d10_21 (walkDM_append d10_22 (walkDM_append d10_23 (walkDM_append d10_24 (walkDM_append d10_25 (d10_end))))))))))))))))))))))))))
  rw [show 100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (10)))))))))))))))))))))))))) = 2610 from rfl] at h
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ckD11_head : ckD11.getD 0 s4134 = s4134 := cstEq_eq (by decide +kernel)

theorem drainW11 : walkDM stw11 11 3188 s4134 endD11.2 = true := by
  rw [← ckD11_head]
  have h := walkDM_append d11_00 (walkDM_append d11_01 (walkDM_append d11_02 (walkDM_append d11_03 (walkDM_append d11_04 (walkDM_append d11_05 (walkDM_append d11_06 (walkDM_append d11_07 (walkDM_append d11_08 (walkDM_append d11_09 (walkDM_append d11_10 (walkDM_append d11_11 (walkDM_append d11_12 (walkDM_append d11_13 (walkDM_append d11_14 (walkDM_append d11_15 (walkDM_append d11_16 (walkDM_append d11_17 (walkDM_append d11_18 (walkDM_append d11_19 (walkDM_append d11_20 (walkDM_append d11_21 (walkDM_append d11_22 (walkDM_append d11_23 (walkDM_append d11_24 (walkDM_append d11_25 (walkDM_append d11_26 (walkDM_append d11_27 (walkDM_append d11_28 (walkDM_append d11_29 (walkDM_append d11_30 (d11_end)))))))))))))))))))))))))))))))
  rw [show 100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (88))))))))))))))))))))))))))))))) = 3188 from rfl] at h
  exact h

end Sol.TcAnyM
