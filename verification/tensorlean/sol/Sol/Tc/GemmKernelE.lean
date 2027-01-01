import Sol.Tc.GemmChecksE
import Sol.Tc.GemmKernelG

/-! # The kernel checks of one K for the edge tiles, as a tactic (as `GemmKernelG`) -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc
open Sol.Tc.GemmRunG (GK nT)
open Sol.Tc.GemmRunE Sol.Tc.GemmPosE Sol.Tc.GemmInvE Sol.Tc.GemmThreadE Sol.Tc.GemmEpiE
open Sol.Tc.GemmAddrE Sol.Tc.GemmBridgeE Sol.Tc.GemmFootE Sol.Tc.GemmGridE Sol.Tc.GemmFragE
open Sol.Tc.GemmOutE Sol.Tc.GemmErrE

namespace Sol.Tc

theorem allPlaces_of [GK] [GKE] {P : Nat → Nat → Bool} (h : (List.range kE).all (P 0) = true)
    (ht : ((List.range 16).all fun m => (List.range (lenV m)).all fun j => P m (kE + j)) = true) : allPlaces P = true :=
  Bool.and_eq_true_iff.mpr ⟨h, ht⟩

/-- The checks about every place of the shared trace, evaluated together. -/
macro "gemm_placesE" : term => `(
    fused 200 (578 * GK.nT + 887)
    (L := [kpred% placesOK, kpred% startOK, kpred% stepsOK, kpred% frOK, kpred% stvOK, kpred% tabChk])
    (by decide +kernel) (by keach))

/-- The proof of `ChecksE`, from the checked stretches of the edge tiles' shared trace. -/
macro "gemm_checksE " s:term:max l:term:max : term => `(
    have h := gemm_placesE
    {
    stretch_ok := $s
    stretch_last := $l
    stretch_stop := by decide +kernel
    ck_zero := by decide +kernel
    tail_ok := by keach
    th_ok := by keach
    outPart_ok := by kcases <;> (unfold outPartE; exact all_parts 4 (n := 4) (by decide +kernel) (by keach))
    lenV_le := by keach
    ldmL_eq := rfl
    mmaL_eq := rfl
    shflsL_eq := rfl
    ldvL_eq := rfl
    stwL_eq := rfl
    cpaD_eq := rfl
    placesOK_ok := h.1
    tailsOK_ok := by decide +kernel
    startOK_ok := allPlaces_of h.2.1 (by decide +kernel)
    stepsOK_ok := allPlaces_of h.2.2.1 (by decide +kernel)
    keysOK_ok := by decide +kernel
    instrsOK_ok := by decide +kernel
    frOK_ok := allPlaces_of h.2.2.2.1 (by decide +kernel)
    stvOK_ok := allPlaces_of h.2.2.2.2.1 (by decide +kernel)
    cpaLOK_ok := by decide +kernel
    alOK_ok := by kchunk 32
    slotsOK_ok := by decide +kernel
    tabChk_ok := h.2.2.2.2.2.1
    tailChk_ok := by decide +kernel
    cpaL_nil := rfl
    gsOK_ok := by decide +kernel
    cpaCellOK_ok := by unfold cpaCellOK; exact all_parts 16 (n := 4) (by decide +kernel) (by keach)
    stvTailOK_ok := by kchunk 4
    wrWalkOK_ok := by kchunk 4
    srcTOK_ok := by exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, by kchunk 32⟩
    rtOK_ok := by kchunk 32
    posOKE_ok := by kchunk 4
    coverOKE_ok := by decide +kernel
    cvtOK_ok := by decide +kernel })

end Sol.Tc
