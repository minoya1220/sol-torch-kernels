import Sol.Tc.GemmInstrE
import Sol.Tc.GemmGridDefG

/-! # The edge launch's grid theorem: the checks (see `GemmGridE`)

Choice 0's trace takes every store branch, and its 16 output writes come in four blocks of four,
one block for each store branch (`wb`). Every choice's tail writes only writes of the blocks whose
branch it takes (`wrWalkOK`). Each output write is 32-bit, unguarded, and its address, for each
thread, is `pC + 2 (z M N + row N + col) + r` with `row` and `col` the two sides of its branch's
test and `0 ≤ r ≤ 12` (`wrCert`); each copy's source is `pA + (128 * nT) (z M + row) + r` or
`pB + (128 * nT) (z N + row) + r` with `row` its row test's side and `0 ≤ r ≤ (128 * nT - 16)` (`srcCert`). -/

namespace Sol.Tc.GemmGridE
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.Tc.GemmRunE
open Sol.Tc.Gemm (body flat)
open Sol.Tc.GemmGridG (shvCase_w pure_w noGStOK noGStOK_ok)
open Sol.Tc.Poly (Poly pev ival eval InB allDvd sub add scale mul atom const)
open PtxSem.Symbolic.GridSoundVal (SymGlobalWrite)
open Sol.Tc.GemmRunG (GK nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open Checks (nT_ge nT_le KK_eq nH_le)
open ChecksE

variable [GK] [Checks] [GKE] [ChecksE]

set_option maxRecDepth 100000 in
theorem tcCaseS_w {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (h : tcCaseS TLS defV pr gi = some r) : r.writes = [] := by
  unfold tcCaseS at h
  rcases hg : gi.guard with _ | g
  swap
  · simp only [hg] at h; cases h
  rcases hi : gi.instr with _ | _ | _ <;> simp only [hg, hi] at h
  all_goals first | (cases h; done) | skip
  case ldmatrix tr ds a =>
    rcases hn : occOf TLS.K pr gi.site with _ | n <;> simp only [hn, bind, Option.bind] at h
    · cases h
    rcases hA : TLS.ldm.lookup (gi.site, n) with _ | A <;> simp only [hA] at h
    · cases h
    split_ifs at h; cases h; rfl
  case mmaSync shape ty d a b c f =>
    rcases hn : occOf TLS.K pr gi.site with _ | n <;> simp only [hn, bind, Option.bind] at h
    · cases h
    rcases hA : TLS.mma.lookup (gi.site, n) with _ | ⟨As, Bs, Cs⟩ <;> simp only [hA] at h
    · cases h
    split_ifs at h; cases h; rfl
  case cpAsync dA sA size o =>
    rcases o with _ | o
    · simp at h
    simp only at h
    rcases hn : occOf TLS.K pr gi.site with _ | n <;> simp only [hn, bind, Option.bind] at h
    · cases h
    have hnone : TLS.cpa.lookup (gi.site, n) = none := by
      rw [show TLS.cpa = cpaL from rfl, ChecksE.cpaL_nil]; rfl
    rw [hnone] at h
    simp only at h
    rcases hA : TLS.cpaS.lookup (gi.site, n) with _ | ⟨Dt, St, Pt⟩ <;> simp only [hA] at h
    · cases h
    split_ifs at h; cases h; rfl

set_option maxRecDepth 100000 in
/-- Global writes only at a global vector store. -/
theorem iex_w {pr : PureRegs} {gi : GInstr} {r : PureExecResult} (hie : iex pr gi = some r)
    (hm : gi ∈ flat body) : r.writes = [] ∨ ∃ t w a vs, gi.instr = .stv .global t w a vs := by
  have hng := List.all_eq_true.mp noGStOK_ok gi hm
  have hie' : pathExecTS 0 DL TLS block ps rmG decAllE pr (.instr gi) = some r := hie
  simp only [pathExecTS] at hie'
  split_ifs at hie' with h1 h2 h3
  · cases hie'; exact .inl rfl
  · exact .inl (shvCase_w hie')
  · exact .inl (tcCaseS_w hie')
  · obtain ⟨r0, h0, hr⟩ := Option.map_eq_some_iff.mp hie'
    have := pure_w h0 (fun t w a v he => by rw [he] at hng; simp at hng)
    subst hr
    exact this

theorem wEq_eq {w w' : SymGlobalWrite} (h : wEq w w' = true) : w = w' := by
  simp only [wEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  cases w; cases w'
  simp only at h1 h2 h3 h4
  rw [(symTermEq_iff _ _).mp h1, (symTermEq_iff _ _).mp h2, h3, (symTermEq_iff _ _).mp h4]

end Sol.Tc.GemmGridE
