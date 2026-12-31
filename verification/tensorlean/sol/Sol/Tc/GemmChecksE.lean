import Sol.Tc.GemmDefsE

/-! # The facts the kernel checks for partial edge tiles, for each K (as `GemmChecksG`) -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc
open Sol.Tc.GemmRunG (GK nT)
open Sol.Tc.GemmRunE Sol.Tc.GemmPosE Sol.Tc.GemmInvE Sol.Tc.GemmThreadE Sol.Tc.GemmEpiE
open Sol.Tc.GemmAddrE Sol.Tc.GemmBridgeE Sol.Tc.GemmFootE Sol.Tc.GemmGridE Sol.Tc.GemmFragE
open Sol.Tc.GemmOutE Sol.Tc.GemmErrE

namespace Sol.Tc

class ChecksE [GK] [GKE] : Prop where
  stretch_ok : ∀ j < kE / 200, stretchTabOK Gemm.body iex decAllE ginfo 200 (ck j) (ck (j + 1)) (tab j) = true
  stretch_last : stretchTabOK Gemm.body iex decAllE ginfo (kE % 200) (ck (kE / 200)) cEndLE (tab (kE / 200)) = true
  stretch_stop : ctstep Gemm.body iex decAllE cEndLE = none
  ck_zero : cstEq (ck 0) cs0 = true
  tail_ok : ∀ m < 16, tailOK m = true
  th_ok : ∀ a < 4, thOK a = true
  outPart_ok : ∀ a < 8, outPartE a = true
  lenV_le : ∀ m < 16, lenV m ≤ 77
  ldmL_eq : Sol.Tc.GemmRunE.ldmL = Sol.Tc.GemmRunG.ldmL
  mmaL_eq : Sol.Tc.GemmRunE.mmaL = Sol.Tc.GemmRunG.mmaL
  shflsL_eq : Sol.Tc.GemmRunE.shflsL = Sol.Tc.GemmRunG.shflsL
  ldvL_eq : Sol.Tc.GemmRunE.ldvL = Sol.Tc.GemmRunG.ldvL
  stwL_eq : Sol.Tc.GemmRunE.stwL = Sol.Tc.GemmRunG.stwL
  cpaD_eq : Sol.Tc.GemmRunE.cpaSL.map (fun e => (e.1, e.2.1)) = Sol.Tc.GemmRunG.cpaL.map (fun e => (e.1, e.2.1))
  placesOK_ok : placesOK = true
  tailsOK_ok : tailsOK = true
  startOK_ok : startOK = true
  stepsOK_ok : stepsOK = true
  keysOK_ok : keysOK = true
  instrsOK_ok : instrsOK = true
  frOK_ok : frOK = true
  stvOK_ok : stvOK = true
  cpaLOK_ok : cpaLOK = true
  sizeOK_ok : sizeOK = true
  alOK_ok : alOK = true
  slotsOK_ok : slotsOK = true
  tabChk_ok : tabChk = true
  tailChk_ok : tailChk = true
  cpaL_nil : cpaL = []
  gsOK_ok : gsOK = true
  cpaCellOK_ok : cpaCellOK = true
  stvTailOK_ok : stvTailOK = true
  wrWalkOK_ok : wrWalkOK = true
  wb_len : wb.length = 4
  srcTOK_ok : srcTOK = true
  rtOK_ok : rtOK = true
  posOKE_ok : posOKE = true
  coverOKE_ok : coverOKE = true
  cvtOK_ok : cvtOK = true

end Sol.Tc
