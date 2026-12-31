import Sol.Tc.GemmDefsG

/-! # The facts the kernel checks, for each K

`Checks` lists every fact about the recorded trace that the full-tile proofs use. The proofs take it as an
argument, so they are checked once; each K proves the fields by evaluation (`K192/`, `K256/`, `K512/`). -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc
open Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG Sol.Tc.GemmThreadG Sol.Tc.GemmWarpG
open Sol.Tc.GemmEpiG Sol.Tc.GemmAddrG Sol.Tc.GemmEnvG Sol.Tc.GemmEpiTabG Sol.Tc.GemmIexG
open Sol.Tc.GemmFootG Sol.Tc.GemmInstrG Sol.Tc.GemmGridG Sol.Tc.GemmFragG Sol.Tc.GemmOutG
open Sol.Tc.GemmErrG

namespace Sol.Tc

class Checks [GK] : Prop where
  nT_ge : 3 ≤ nT
  nT_le : nT ≤ 8
  KK_eq : KK = 64 * nT
  nH_le : nH ≤ 32
  stretch_ok : ∀ j < nEnd / 200, stretchTabOK Gemm.body iex decAllG ginfo 200 (ck j) (ck (j + 1)) (tab j) = true
  stretch_last : stretchTabOK Gemm.body iex decAllG ginfo (nEnd % 200) (ck (nEnd / 200)) cEndLG (tab (nEnd / 200)) = true
  ck_zero : cstEq (ck 0) cs0 = true
  cEnd_fr : cEndLG.fr = []
  bars_at : ∀ p < nT + 4, ph (barsL.getD p 0 + 1) = p + 1 ∧
    (p + 1 < nT + 4 → barsL.getD p 0 + 1 ≤ barsL.getD (p + 1) 0) ∧ barsL.getD p 0 ≤ 578 * nT + 760 ∧
    (p ≤ nT + 2 → barsL.getD p 0 ≤ 578 * nT + 700)
  bars_late : ∀ p < nT + 4, (578 * nT + 701 ≤ barsL.getD p 0 ↔ nT + 3 ≤ p)
  bars_mem : ∀ b ∈ barsL, 312 ≤ b ∧ ph b < nT + 4 ∧ barsL.getD (ph b) 0 = b
  cpa_range : ∀ q ∈ cpaPos, 351 ≤ q ∧ q < nEnd
  cpa_len : cpaPos.length = 8 * nT
  ldm_len : ldmPosL.length = 16 * nT + 4
  mmaSites_len : mmaSites.length = 32
  epi_wrOK_ok : ∀ a < 8, Sol.Tc.GemmEpiTabG.wrOK a = true
  grid_ok : ∀ a < 4, Sol.Tc.GemmGridG.wrOK a = true ∧ Sol.Tc.GemmGridG.srcRangeOK a = true
  outPart_ok : ∀ a < 8, outPart a = true
  placesOK_ok : placesOK = true
  ph7OK_ok : ph7OK = true
  lateOK_ok : lateOK = true
  startOK_ok : startOK = true
  stepsOK_ok : stepsOK = true
  keysOK_ok : keysOK = true
  frOK_ok : frOK = true
  ph_end : ph nEnd = (nT + 4)
  stvOK_ok : stvOK = true
  cpaLOK_ok : cpaLOK = true
  alOK_ok : alOK = true
  slotsOK_ok : slotsOK = true
  ldmLOK_ok : ldmLOK = true
  ldPosOK_ok : ldPosOK = true
  ldOK_ok : ldOK = true
  lwMono_ok : lwMono = true
  phLow_ok : phLow = true
  ldIdxOK_ok : ldIdxOK = true
  mmaLOK_ok : mmaLOK = true
  ldSitePhOK_ok : ldSitePhOK = true
  mmaPosOK_ok : mmaPosOK = true
  mmaSitePhOK_ok : mmaSitePhOK = true
  mmaShapeOK_ok : mmaShapeOK = true
  ldTabOK_ok : ldTabOK = true
  shflPosOK_ok : shflPosOK = true
  stwLOK_ok : stwLOK = true
  ldvLOK_ok : ldvLOK = true
  stAlOK_ok : stAlOK = true
  stSlotsOK_ok : stSlotsOK = true
  wrLen_ok : wrLen = true
  stPlOK_ok : stPlOK = true
  ldPlOK_ok : ldPlOK = true
  ph8OK_ok : ph8OK = true
  cpaCellOK_ok : cpaCellOK = true
  stvAt_ok : stvAt 896 = true ∧ stvAt 919 = true ∧ stvAt 942 = true ∧ stvAt 962 = true
  stvPlOK_ok : stvPlOK = true
  tabOK_ok : tabOK = true
  cpaKeyOK_ok : cpaKeyOK = true
  srcTOK_ok : srcTOK = true
  rowOK_ok : rowOK = true
  ldKeyOK_ok : ldKeyOK = true
  opOK_ok : opOK = true
  rowTOK_ok : rowTOK = true
  wrT2OK_ok : wrT2OK = true
  wrLitOK_ok : wrLitOK = true
  wrAtOK_ok : wrAtOK = true
  coverOK_ok : coverOK = true
  stwTreesOK_ok : stwTreesOK = true
  range256 : List.range (64 * nT) = (List.range (4 * nT)).flatMap fun ch => (List.range 16).map (16 * ch + ·)
  treesOK_ok : treesOK = true
  cvtOK_ok : cvtOK = true
  leafRowsOK_ok : leafRowsOK = true

end Sol.Tc
