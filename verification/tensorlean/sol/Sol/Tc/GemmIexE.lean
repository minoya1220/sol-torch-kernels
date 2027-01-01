import Sol.Tc.GemmLaunchE
import Sol.Tc.GemmIexG

/-! # What one instruction's step records (edge launch)

For the executor with predicated copies: a copy records the reads of its eight 16-bit source cells, each guarded by
its row test, and its source range; no other instruction records a read. -/

namespace Sol.Tc.GemmIexE
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.Tc.GemmRunE
open Sol.Tc.GemmIexG (noGLdOK noGLdOK_ok shvCase_res pure_res)
open Sol.Tc.Gemm (body flat)
open Sol.Tc.GemmRunG (GK nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open Checks (nT_ge nT_le KK_eq nH_le)
open ChecksE

variable [GK] [Checks] [GKE] [ChecksE]

set_option maxRecDepth 100000 in
theorem tcCaseS_res {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (h : tcCaseS TLS defV pr gi = some r) :
    r.iteGuards = [] ∧ ((r.reads = [] ∧ r.stvBases = []) ∨
      ∃ m Dt St Pt, occOf K pr gi.site = some m ∧ (∃ d s n o, gi.instr = .cpAsync d s n (some o)) ∧
        cpaSL.lookup (gi.site, m) = some (Dt, St, Pt) ∧ r.reads = cpaReadsP St Pt ∧
        r.stvBases = [⟨St, .w16, 8⟩]) := by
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
    split_ifs at h; cases h; simp
  case mmaSync shape ty d a b c f =>
    rcases hn : occOf TLS.K pr gi.site with _ | n <;> simp only [hn, bind, Option.bind] at h
    · cases h
    rcases hA : TLS.mma.lookup (gi.site, n) with _ | ⟨As, Bs, Cs⟩ <;> simp only [hA] at h
    · cases h
    split_ifs at h; cases h; simp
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
    split_ifs at h; cases h
    exact ⟨rfl, .inr ⟨n, Dt, St, Pt, hn, ⟨dA, sA, size, o, rfl⟩, hA, rfl, rfl⟩⟩

set_option maxRecDepth 100000 in
/-- What one instruction's step records: no branch guards; reads and a source range only for a
copy, and a store range only for a global vector store. -/
theorem iex_shape {pr : PureRegs} {gi : GInstr} {r : PureExecResult} (hie : iex pr gi = some r)
    (hm : gi ∈ flat body) :
    r.iteGuards = [] ∧
    ((r.reads = [] ∧ r.stvBases = []) ∨
     (∃ m Dt St Pt, occOf K pr gi.site = some m ∧ (∃ d s n o, gi.instr = .cpAsync d s n (some o)) ∧
        cpaSL.lookup (gi.site, m) = some (Dt, St, Pt) ∧ r.reads = cpaReadsP St Pt ∧
        r.stvBases = [⟨St, .w16, 8⟩]) ∨
     (∃ t w a vs, gi.instr = .stv .global t w a vs ∧ r.reads = [] ∧
        r.stvBases = [⟨pr.addr a, t.width, vs.length⟩])) := by
  have hng := List.all_eq_true.mp noGLdOK_ok gi hm
  have hie' : pathExecTS 0 DL TLS block ps rmG decAllE pr (.instr gi) = some r := hie
  simp only [pathExecTS] at hie'
  split_ifs at hie' with h1 h2 h3
  · cases hie'; simp
  · obtain ⟨h1, h2, h3⟩ := shvCase_res hie'
    exact ⟨h1, .inl ⟨h2, h3⟩⟩
  · obtain ⟨hit, hcase⟩ := tcCaseS_res hie'
    refine ⟨hit, ?_⟩
    rcases hcase with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · obtain ⟨r0, h0, rfl⟩ := Option.map_eq_some_iff.mp hie'
    have hp := pure_res h0
      (fun t w d a he => by rw [he] at hng; simp at hng) (fun t w ds a he => by rw [he] at hng; simp at hng)
    obtain ⟨hi, hc⟩ := hp
    refine ⟨hi, ?_⟩
    rcases hc with h | h
    · exact .inl h
    · exact .inr (.inr h)

end Sol.Tc.GemmIexE
