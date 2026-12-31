import Sol.TcAnyM.CellT
import Sol.TcAnyM.CB.CB_2_0
import Sol.TcAnyM.CB.CB_2_16
import Sol.TcAnyM.CB.CB_2_32
import Sol.TcAnyM.CB.CB_2_48
import Sol.TcAnyM.CB.CB_2_64
import Sol.TcAnyM.CB.CB_2_80
import Sol.TcAnyM.CB.CB_2_96
import Sol.TcAnyM.CB.CB_2_112
import Sol.TcAnyM.CB.CB_4_0
import Sol.TcAnyM.CB.CB_4_16
import Sol.TcAnyM.CB.CB_4_32
import Sol.TcAnyM.CB.CB_4_48
import Sol.TcAnyM.CB.CB_4_64
import Sol.TcAnyM.CB.CB_4_80
import Sol.TcAnyM.CB.CB_4_96
import Sol.TcAnyM.CB.CB_4_112
import Sol.TcAnyM.CB.CB_8_0
import Sol.TcAnyM.CB.CB_8_16
import Sol.TcAnyM.CB.CB_8_32
import Sol.TcAnyM.CB.CB_8_48
import Sol.TcAnyM.CB.CB_8_64
import Sol.TcAnyM.CB.CB_8_80
import Sol.TcAnyM.CB.CB_8_96
import Sol.TcAnyM.CB.CB_8_112
import Sol.TcAnyM.CB.CB_16_0
import Sol.TcAnyM.CB.CB_16_16
import Sol.TcAnyM.CB.CB_16_32
import Sol.TcAnyM.CB.CB_16_48
import Sol.TcAnyM.CB.CB_16_64
import Sol.TcAnyM.CB.CB_16_80
import Sol.TcAnyM.CB.CB_16_96
import Sol.TcAnyM.CB.CB_16_112
import Sol.TcAnyM.CB.CB_32_0
import Sol.TcAnyM.CB.CB_32_16
import Sol.TcAnyM.CB.CB_32_32
import Sol.TcAnyM.CB.CB_32_48
import Sol.TcAnyM.CB.CB_32_64
import Sol.TcAnyM.CB.CB_32_80
import Sol.TcAnyM.CB.CB_32_96
import Sol.TcAnyM.CB.CB_32_112
import Sol.TcAnyM.CB.CB_64_0
import Sol.TcAnyM.CB.CB_64_16
import Sol.TcAnyM.CB.CB_64_32
import Sol.TcAnyM.CB.CB_64_48
import Sol.TcAnyM.CB.CB_64_64
import Sol.TcAnyM.CB.CB_64_80
import Sol.TcAnyM.CB.CB_64_96
import Sol.TcAnyM.CB.CB_64_112
import Sol.TcAnyM.CB.CB_128_0
import Sol.TcAnyM.CB.CB_128_16
import Sol.TcAnyM.CB.CB_128_32
import Sol.TcAnyM.CB.CB_128_48
import Sol.TcAnyM.CB.CB_128_64
import Sol.TcAnyM.CB.CB_128_80
import Sol.TcAnyM.CB.CB_128_96
import Sol.TcAnyM.CB.CB_128_112

/-! # The launch boxes the copy-cell check passes for

`CovT z T`: at most 2 batches with any `T ≤ 1003` (K up to 64192), down to at most 128 batches with
`T ≤ 16` (K up to 1024). Each box's check is split in eight kernel checks (`CB/`). -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcKS.GemmRunG

/-- The launches the copy-cell boxes cover: batches `z` and k-tiles `T`. -/
def CovT (z T : Nat) : Prop :=
  (z ≤ 2 ∧ T ≤ 1003) ∨ (z ≤ 4 ∧ T ≤ 685) ∨ (z ≤ 8 ∧ T ≤ 293) ∨ (z ≤ 16 ∧ T ≤ 137) ∨
    (z ≤ 32 ∧ T ≤ 66) ∨ (z ≤ 64 ∧ T ≤ 32) ∨ (z ≤ 128 ∧ T ≤ 16)

theorem box_of {z T : Nat} (h : CovT z T) : ∃ Z B9, cpaCellOK Z B9 = true ∧ z ≤ Z ∧ T - 3 ≤ B9 := by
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
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨2, 1000, cpaCellOK_of _ _ c2 cpa_len, h1, by omega⟩
  · exact ⟨4, 682, cpaCellOK_of _ _ c4 cpa_len, h1, by omega⟩
  · exact ⟨8, 290, cpaCellOK_of _ _ c8 cpa_len, h1, by omega⟩
  · exact ⟨16, 134, cpaCellOK_of _ _ c16 cpa_len, h1, by omega⟩
  · exact ⟨32, 63, cpaCellOK_of _ _ c32 cpa_len, h1, by omega⟩
  · exact ⟨64, 29, cpaCellOK_of _ _ c64 cpa_len, h1, by omega⟩
  · exact ⟨128, 13, cpaCellOK_of _ _ c128 cpa_len, h1, by omega⟩

end Sol.TcAnyM.ThreadM
