import Sol.Tc.GemmChecksE
import Sol.Tc.GemmKernelG

/-! # The kernel checks of one K for the edge tiles, as a tactic (as `GemmKernelG`) -/

namespace Sol.Tc

/-- The proof of `ChecksE`, from the checked stretches of the edge tiles' shared trace. -/
macro "gemm_checksE " s:term:max l:term:max : term => `({
    stretch_ok := $s
    stretch_last := $l
    stretch_stop := by decide +kernel
    ck_zero := by decide +kernel
    tail_ok := by keach
    th_ok := by keach
    outPart_ok := by keach
    lenV_le := by keach
    ldmL_eq := rfl
    mmaL_eq := rfl
    shflsL_eq := rfl
    ldvL_eq := rfl
    stwL_eq := rfl
    cpaD_eq := rfl
    placesOK_ok := by kchunk 1000
    tailsOK_ok := by decide +kernel
    startOK_ok := by exact Bool.and_eq_true_iff.mpr ⟨by kchunk 1000, by decide +kernel⟩
    stepsOK_ok := by exact Bool.and_eq_true_iff.mpr ⟨by kchunk 1000, by decide +kernel⟩
    keysOK_ok := by decide +kernel
    instrsOK_ok := by decide +kernel
    frOK_ok := by exact Bool.and_eq_true_iff.mpr ⟨by kchunk 1000, by decide +kernel⟩
    stvOK_ok := by exact Bool.and_eq_true_iff.mpr ⟨by kchunk 1000, by decide +kernel⟩
    cpaLOK_ok := by decide +kernel
    sizeOK_ok := by decide +kernel
    alOK_ok := by kchunk 32
    slotsOK_ok := by decide +kernel
    tabChk_ok := by kchunk 1000
    tailChk_ok := by decide +kernel
    cpaL_nil := rfl
    gsOK_ok := by decide +kernel
    cpaCellOK_ok := by decide +kernel
    stvTailOK_ok := by decide +kernel
    wrWalkOK_ok := by decide +kernel
    wb_len := by decide +kernel
    srcTOK_ok := by exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, by kchunk 32⟩
    rtOK_ok := by kchunk 32
    posOKE_ok := by decide +kernel
    coverOKE_ok := by decide +kernel
    cvtOK_ok := by decide +kernel })

end Sol.Tc
