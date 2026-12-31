import Sol.TcAnyM.SR.SR_2_0
import Sol.TcAnyM.SR.SR_2_1
import Sol.TcAnyM.SR.SR_2_2
import Sol.TcAnyM.SR.SR_2_3
import Sol.TcAnyM.SR.SR_2_4
import Sol.TcAnyM.SR.SR_2_5
import Sol.TcAnyM.SR.SR_2_6
import Sol.TcAnyM.SR.SR_2_7
import Sol.TcAnyM.SR.SR_2_8
import Sol.TcAnyM.SR.SR_2_9
import Sol.TcAnyM.SR.SR_2_10
import Sol.TcAnyM.SR.SR_2_11
import Sol.TcAnyM.SR.SR_2_12
import Sol.TcAnyM.SR.SR_2_13
import Sol.TcAnyM.SR.SR_2_14
import Sol.TcAnyM.SR.SR_2_15
import Sol.TcAnyM.SR.SR_4_0
import Sol.TcAnyM.SR.SR_4_1
import Sol.TcAnyM.SR.SR_4_2
import Sol.TcAnyM.SR.SR_4_3
import Sol.TcAnyM.SR.SR_4_4
import Sol.TcAnyM.SR.SR_4_5
import Sol.TcAnyM.SR.SR_4_6
import Sol.TcAnyM.SR.SR_4_7
import Sol.TcAnyM.SR.SR_4_8
import Sol.TcAnyM.SR.SR_4_9
import Sol.TcAnyM.SR.SR_4_10
import Sol.TcAnyM.SR.SR_4_11
import Sol.TcAnyM.SR.SR_4_12
import Sol.TcAnyM.SR.SR_4_13
import Sol.TcAnyM.SR.SR_4_14
import Sol.TcAnyM.SR.SR_4_15
import Sol.TcAnyM.SR.SR_8_0
import Sol.TcAnyM.SR.SR_8_1
import Sol.TcAnyM.SR.SR_8_2
import Sol.TcAnyM.SR.SR_8_3
import Sol.TcAnyM.SR.SR_8_4
import Sol.TcAnyM.SR.SR_8_5
import Sol.TcAnyM.SR.SR_8_6
import Sol.TcAnyM.SR.SR_8_7
import Sol.TcAnyM.SR.SR_8_8
import Sol.TcAnyM.SR.SR_8_9
import Sol.TcAnyM.SR.SR_8_10
import Sol.TcAnyM.SR.SR_8_11
import Sol.TcAnyM.SR.SR_8_12
import Sol.TcAnyM.SR.SR_8_13
import Sol.TcAnyM.SR.SR_8_14
import Sol.TcAnyM.SR.SR_8_15
import Sol.TcAnyM.SR.SR_16_0
import Sol.TcAnyM.SR.SR_16_1
import Sol.TcAnyM.SR.SR_16_2
import Sol.TcAnyM.SR.SR_16_3
import Sol.TcAnyM.SR.SR_16_4
import Sol.TcAnyM.SR.SR_16_5
import Sol.TcAnyM.SR.SR_16_6
import Sol.TcAnyM.SR.SR_16_7
import Sol.TcAnyM.SR.SR_16_8
import Sol.TcAnyM.SR.SR_16_9
import Sol.TcAnyM.SR.SR_16_10
import Sol.TcAnyM.SR.SR_16_11
import Sol.TcAnyM.SR.SR_16_12
import Sol.TcAnyM.SR.SR_16_13
import Sol.TcAnyM.SR.SR_16_14
import Sol.TcAnyM.SR.SR_16_15
import Sol.TcAnyM.SR.SR_32_0
import Sol.TcAnyM.SR.SR_32_1
import Sol.TcAnyM.SR.SR_32_2
import Sol.TcAnyM.SR.SR_32_3
import Sol.TcAnyM.SR.SR_32_4
import Sol.TcAnyM.SR.SR_32_5
import Sol.TcAnyM.SR.SR_32_6
import Sol.TcAnyM.SR.SR_32_7
import Sol.TcAnyM.SR.SR_32_8
import Sol.TcAnyM.SR.SR_32_9
import Sol.TcAnyM.SR.SR_32_10
import Sol.TcAnyM.SR.SR_32_11
import Sol.TcAnyM.SR.SR_32_12
import Sol.TcAnyM.SR.SR_32_13
import Sol.TcAnyM.SR.SR_32_14
import Sol.TcAnyM.SR.SR_32_15
import Sol.TcAnyM.SR.SR_64_0
import Sol.TcAnyM.SR.SR_64_1
import Sol.TcAnyM.SR.SR_64_2
import Sol.TcAnyM.SR.SR_64_3
import Sol.TcAnyM.SR.SR_64_4
import Sol.TcAnyM.SR.SR_64_5
import Sol.TcAnyM.SR.SR_64_6
import Sol.TcAnyM.SR.SR_64_7
import Sol.TcAnyM.SR.SR_64_8
import Sol.TcAnyM.SR.SR_64_9
import Sol.TcAnyM.SR.SR_64_10
import Sol.TcAnyM.SR.SR_64_11
import Sol.TcAnyM.SR.SR_64_12
import Sol.TcAnyM.SR.SR_64_13
import Sol.TcAnyM.SR.SR_64_14
import Sol.TcAnyM.SR.SR_64_15
import Sol.TcAnyM.SR.SR_128_0
import Sol.TcAnyM.SR.SR_128_1
import Sol.TcAnyM.SR.SR_128_2
import Sol.TcAnyM.SR.SR_128_3
import Sol.TcAnyM.SR.SR_128_4
import Sol.TcAnyM.SR.SR_128_5
import Sol.TcAnyM.SR.SR_128_6
import Sol.TcAnyM.SR.SR_128_7
import Sol.TcAnyM.SR.SR_128_8
import Sol.TcAnyM.SR.SR_128_9
import Sol.TcAnyM.SR.SR_128_10
import Sol.TcAnyM.SR.SR_128_11
import Sol.TcAnyM.SR.SR_128_12
import Sol.TcAnyM.SR.SR_128_13
import Sol.TcAnyM.SR.SR_128_14
import Sol.TcAnyM.SR.SR_128_15
import Sol.TcAnyM.CellBoxT

/-! # The exact source check for each box -/

namespace Sol.TcAnyM.ThreadM

theorem box_ofS {z T : Nat} (h : CovT z T) :
    ∃ Z B9, cpaCellOK Z B9 = true ∧ srcOK Z B9 = true ∧ z ≤ Z ∧ T - 3 ≤ B9 := by
  have c2 : ∀ a < 8, cpaCellOKr 2 1000 (16 * a) 16 = true := by
    intro a ha; interval_cases a
    · exact cb_2_0
    · exact cb_2_16
    · exact cb_2_32
    · exact cb_2_48
    · exact cb_2_64
    · exact cb_2_80
    · exact cb_2_96
    · exact cb_2_112
  have c4 : ∀ a < 8, cpaCellOKr 4 682 (16 * a) 16 = true := by
    intro a ha; interval_cases a
    · exact cb_4_0
    · exact cb_4_16
    · exact cb_4_32
    · exact cb_4_48
    · exact cb_4_64
    · exact cb_4_80
    · exact cb_4_96
    · exact cb_4_112
  have c8 : ∀ a < 8, cpaCellOKr 8 290 (16 * a) 16 = true := by
    intro a ha; interval_cases a
    · exact cb_8_0
    · exact cb_8_16
    · exact cb_8_32
    · exact cb_8_48
    · exact cb_8_64
    · exact cb_8_80
    · exact cb_8_96
    · exact cb_8_112
  have c16 : ∀ a < 8, cpaCellOKr 16 134 (16 * a) 16 = true := by
    intro a ha; interval_cases a
    · exact cb_16_0
    · exact cb_16_16
    · exact cb_16_32
    · exact cb_16_48
    · exact cb_16_64
    · exact cb_16_80
    · exact cb_16_96
    · exact cb_16_112
  have c32 : ∀ a < 8, cpaCellOKr 32 63 (16 * a) 16 = true := by
    intro a ha; interval_cases a
    · exact cb_32_0
    · exact cb_32_16
    · exact cb_32_32
    · exact cb_32_48
    · exact cb_32_64
    · exact cb_32_80
    · exact cb_32_96
    · exact cb_32_112
  have c64 : ∀ a < 8, cpaCellOKr 64 29 (16 * a) 16 = true := by
    intro a ha; interval_cases a
    · exact cb_64_0
    · exact cb_64_16
    · exact cb_64_32
    · exact cb_64_48
    · exact cb_64_64
    · exact cb_64_80
    · exact cb_64_96
    · exact cb_64_112
  have c128 : ∀ a < 8, cpaCellOKr 128 13 (16 * a) 16 = true := by
    intro a ha; interval_cases a
    · exact cb_128_0
    · exact cb_128_16
    · exact cb_128_32
    · exact cb_128_48
    · exact cb_128_64
    · exact cb_128_80
    · exact cb_128_96
    · exact cb_128_112
  have s2 : srcOK 2 1000 = true := srcOK_of (fun a ha => by
    interval_cases a
    · exact sr_2_0
    · exact sr_2_1
    · exact sr_2_2
    · exact sr_2_3
    · exact sr_2_4
    · exact sr_2_5
    · exact sr_2_6
    · exact sr_2_7
    · exact sr_2_8
    · exact sr_2_9
    · exact sr_2_10
    · exact sr_2_11
    · exact sr_2_12
    · exact sr_2_13
    · exact sr_2_14
    · exact sr_2_15
  )
  have s4 : srcOK 4 682 = true := srcOK_of (fun a ha => by
    interval_cases a
    · exact sr_4_0
    · exact sr_4_1
    · exact sr_4_2
    · exact sr_4_3
    · exact sr_4_4
    · exact sr_4_5
    · exact sr_4_6
    · exact sr_4_7
    · exact sr_4_8
    · exact sr_4_9
    · exact sr_4_10
    · exact sr_4_11
    · exact sr_4_12
    · exact sr_4_13
    · exact sr_4_14
    · exact sr_4_15
  )
  have s8 : srcOK 8 290 = true := srcOK_of (fun a ha => by
    interval_cases a
    · exact sr_8_0
    · exact sr_8_1
    · exact sr_8_2
    · exact sr_8_3
    · exact sr_8_4
    · exact sr_8_5
    · exact sr_8_6
    · exact sr_8_7
    · exact sr_8_8
    · exact sr_8_9
    · exact sr_8_10
    · exact sr_8_11
    · exact sr_8_12
    · exact sr_8_13
    · exact sr_8_14
    · exact sr_8_15
  )
  have s16 : srcOK 16 134 = true := srcOK_of (fun a ha => by
    interval_cases a
    · exact sr_16_0
    · exact sr_16_1
    · exact sr_16_2
    · exact sr_16_3
    · exact sr_16_4
    · exact sr_16_5
    · exact sr_16_6
    · exact sr_16_7
    · exact sr_16_8
    · exact sr_16_9
    · exact sr_16_10
    · exact sr_16_11
    · exact sr_16_12
    · exact sr_16_13
    · exact sr_16_14
    · exact sr_16_15
  )
  have s32 : srcOK 32 63 = true := srcOK_of (fun a ha => by
    interval_cases a
    · exact sr_32_0
    · exact sr_32_1
    · exact sr_32_2
    · exact sr_32_3
    · exact sr_32_4
    · exact sr_32_5
    · exact sr_32_6
    · exact sr_32_7
    · exact sr_32_8
    · exact sr_32_9
    · exact sr_32_10
    · exact sr_32_11
    · exact sr_32_12
    · exact sr_32_13
    · exact sr_32_14
    · exact sr_32_15
  )
  have s64 : srcOK 64 29 = true := srcOK_of (fun a ha => by
    interval_cases a
    · exact sr_64_0
    · exact sr_64_1
    · exact sr_64_2
    · exact sr_64_3
    · exact sr_64_4
    · exact sr_64_5
    · exact sr_64_6
    · exact sr_64_7
    · exact sr_64_8
    · exact sr_64_9
    · exact sr_64_10
    · exact sr_64_11
    · exact sr_64_12
    · exact sr_64_13
    · exact sr_64_14
    · exact sr_64_15
  )
  have s128 : srcOK 128 13 = true := srcOK_of (fun a ha => by
    interval_cases a
    · exact sr_128_0
    · exact sr_128_1
    · exact sr_128_2
    · exact sr_128_3
    · exact sr_128_4
    · exact sr_128_5
    · exact sr_128_6
    · exact sr_128_7
    · exact sr_128_8
    · exact sr_128_9
    · exact sr_128_10
    · exact sr_128_11
    · exact sr_128_12
    · exact sr_128_13
    · exact sr_128_14
    · exact sr_128_15
  )
  rcases h with h | h | h | h | h | h | h
  · exact ⟨2, 1000, cpaCellOK_of _ _ c2 cpa_len, s2, h.1, by omega⟩
  · exact ⟨4, 682, cpaCellOK_of _ _ c4 cpa_len, s4, h.1, by omega⟩
  · exact ⟨8, 290, cpaCellOK_of _ _ c8 cpa_len, s8, h.1, by omega⟩
  · exact ⟨16, 134, cpaCellOK_of _ _ c16 cpa_len, s16, h.1, by omega⟩
  · exact ⟨32, 63, cpaCellOK_of _ _ c32 cpa_len, s32, h.1, by omega⟩
  · exact ⟨64, 29, cpaCellOK_of _ _ c64 cpa_len, s64, h.1, by omega⟩
  · exact ⟨128, 13, cpaCellOK_of _ _ c128 cpa_len, s128, h.1, by omega⟩

end Sol.TcAnyM.ThreadM
