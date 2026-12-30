import Sol.TcAnyM.CellT
import Sol.TcAnyM.CB.CB_128_0
import Sol.TcAnyM.CB.CB_128_32
import Sol.TcAnyM.CB.CB_128_64
import Sol.TcAnyM.CB.CB_128_96
import Sol.TcAnyM.CB.CB_16_0
import Sol.TcAnyM.CB.CB_16_32
import Sol.TcAnyM.CB.CB_16_64
import Sol.TcAnyM.CB.CB_16_96
import Sol.TcAnyM.CB.CB_2_0
import Sol.TcAnyM.CB.CB_2_32
import Sol.TcAnyM.CB.CB_2_64
import Sol.TcAnyM.CB.CB_2_96
import Sol.TcAnyM.CB.CB_32_0
import Sol.TcAnyM.CB.CB_32_32
import Sol.TcAnyM.CB.CB_32_64
import Sol.TcAnyM.CB.CB_32_96
import Sol.TcAnyM.CB.CB_4_0
import Sol.TcAnyM.CB.CB_4_32
import Sol.TcAnyM.CB.CB_4_64
import Sol.TcAnyM.CB.CB_4_96
import Sol.TcAnyM.CB.CB_64_0
import Sol.TcAnyM.CB.CB_64_32
import Sol.TcAnyM.CB.CB_64_64
import Sol.TcAnyM.CB.CB_64_96
import Sol.TcAnyM.CB.CB_8_0
import Sol.TcAnyM.CB.CB_8_32
import Sol.TcAnyM.CB.CB_8_64
import Sol.TcAnyM.CB.CB_8_96

/-! # The launch boxes the copy-cell check passes for

`CovT z T`: at most 2 batches with any `T ≤ 1003` (K up to 64192), down to at most 128 batches with
`T ≤ 16` (K up to 1024). Each box's check is split in four kernel checks (`CB/`). -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcKS.GemmRunG

/-- The launches the copy-cell boxes cover: batches `z` and k-tiles `T`. -/
def CovT (z T : Nat) : Prop :=
  (z ≤ 2 ∧ T ≤ 1003) ∨ (z ≤ 4 ∧ T ≤ 685) ∨ (z ≤ 8 ∧ T ≤ 293) ∨ (z ≤ 16 ∧ T ≤ 137) ∨
    (z ≤ 32 ∧ T ≤ 66) ∨ (z ≤ 64 ∧ T ≤ 32) ∨ (z ≤ 128 ∧ T ≤ 16)

theorem box_of {z T : Nat} (h : CovT z T) : ∃ Z B9, cpaCellOK Z B9 = true ∧ z ≤ Z ∧ T - 3 ≤ B9 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨2, 1000, cpaCellOK_of _ _ cb_2_0 cb_2_32 cb_2_64 cb_2_96 cpa_len, h1, by omega⟩
  · exact ⟨4, 682, cpaCellOK_of _ _ cb_4_0 cb_4_32 cb_4_64 cb_4_96 cpa_len, h1, by omega⟩
  · exact ⟨8, 290, cpaCellOK_of _ _ cb_8_0 cb_8_32 cb_8_64 cb_8_96 cpa_len, h1, by omega⟩
  · exact ⟨16, 134, cpaCellOK_of _ _ cb_16_0 cb_16_32 cb_16_64 cb_16_96 cpa_len, h1, by omega⟩
  · exact ⟨32, 63, cpaCellOK_of _ _ cb_32_0 cb_32_32 cb_32_64 cb_32_96 cpa_len, h1, by omega⟩
  · exact ⟨64, 29, cpaCellOK_of _ _ cb_64_0 cb_64_32 cb_64_64 cb_64_96 cpa_len, h1, by omega⟩
  · exact ⟨128, 13, cpaCellOK_of _ _ cb_128_0 cb_128_32 cb_128_64 cb_128_96 cpa_len, h1, by omega⟩

end Sol.TcAnyM.ThreadM
