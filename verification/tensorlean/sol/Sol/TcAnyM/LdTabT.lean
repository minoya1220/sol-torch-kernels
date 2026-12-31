import Sol.TcAnyM.LdTabDefT
import Sol.TcAnyM.LA.LA_0
import Sol.TcAnyM.LA.LA_1
import Sol.TcAnyM.LA.LA_2
import Sol.TcAnyM.LA.LA_3
import Sol.TcAnyM.LA.LA_4
import Sol.TcAnyM.LA.LA_5
import Sol.TcAnyM.LA.LA_6
import Sol.TcAnyM.LA.LA_7
import Sol.TcAnyM.LA.LA_8
import Sol.TcAnyM.LA.LA_9

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG
open PtxSem.Symbolic.Reconstruct.TermEquiv

/-! ## Checks against the recorded tables (kernel-checked in stretches of 26 entries) -/

/-- Every recorded `ldmatrix` entry: its row address for each thread is its slot's, at the stage its
occurrence reads, and the trip shift leaves it alone. -/
def ldAddrOK : Bool := TL.ldm.all ldEntOK

theorem ldm_len : TL.ldm.length = 260 := by decide +kernel

theorem ldAddrOK_ok : ldAddrOK = true := by
  unfold ldAddrOK
  refine List.all_eq_true.mpr fun e he => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hl := ldm_len
  have h : (TL.ldm[i]?).all ldEntOK = true := by
    rcases (by omega : i / 26 = 0 ∨ i / 26 = 1 ∨ i / 26 = 2 ∨ i / 26 = 3 ∨ i / 26 = 4 ∨ i / 26 = 5 ∨ i / 26 = 6 ∨ i / 26 = 7 ∨ i / 26 = 8 ∨ i / 26 = 9) with h | h | h | h | h | h | h | h | h | h
    · exact List.all_eq_true.mp ldEnt_0 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · exact List.all_eq_true.mp ldEnt_1 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · exact List.all_eq_true.mp ldEnt_2 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · exact List.all_eq_true.mp ldEnt_3 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · exact List.all_eq_true.mp ldEnt_4 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · exact List.all_eq_true.mp ldEnt_5 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · exact List.all_eq_true.mp ldEnt_6 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · exact List.all_eq_true.mp ldEnt_7 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · exact List.all_eq_true.mp ldEnt_8 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · exact List.all_eq_true.mp ldEnt_9 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rw [List.getElem?_eq_getElem hi] at h
  simpa using h

/-- The owners and chunks are in range. -/
def ldOCOK : Bool := ldSites.all fun s => (List.range 128).all fun t => decide ((ldOC s t).1 < 128) && decide ((ldOC s t).2 < 8)

theorem ldOCOK_ok : ldOCOK = true := by decide +kernel

end Sol.TcAnyM.ThreadM
