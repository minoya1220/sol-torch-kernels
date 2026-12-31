import Sol.TcAnyM.CtaVT
import Sol.TcAnyM.CellT
import Sol.TcAnyM.StwInvT
import Sol.Tc.GemmIex

/-! # Each instruction's soundness for `T` tiles (`hinstr`): what one step records -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcKS.GemmRunG Sol.Tc.SymTc
open Sol.Tc.Gemm (body flat)

set_option maxRecDepth 100000 in
/-- What one instruction's step of the `T`-tile run records: no branch guards; reads and a source
range only for a copy, and a store range only for a global vector store. -/
theorem iex_shapeT {M T0 m : Nat} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (hie : iexT M T0 m pr gi = some r) (hm : gi ∈ flat body) :
    r.iteGuards = [] ∧
    ((r.reads = [] ∧ r.stvBases = []) ∨
     (∃ n Dt St z, occOf TL.K pr gi.site = some n ∧ (∃ d s nn o, gi.instr = .cpAsync d s nn (some o)) ∧
        (TLx M).cpa.lookup (gi.site, n) = some (Dt, St, z) ∧ r.reads = cpaReads St z ∧
        r.stvBases = [⟨St, .w16, z.toNat / 2⟩]) ∨
     (∃ t w a vs, gi.instr = .stv .global t w a vs ∧ r.reads = [] ∧
        r.stvBases = [⟨pr.addr a, t.width, vs.length⟩])) := by
  have hng := List.all_eq_true.mp Sol.Tc.GemmIex.noGLdOK_ok gi hm
  unfold iexT iexC at hie
  simp only [pathExecT] at hie
  split_ifs at hie with h1 h2 h3
  · cases hie; simp
  · obtain ⟨h1, h2, h3⟩ := Sol.Tc.GemmIex.shvCase_res hie
    exact ⟨h1, .inl ⟨h2, h3⟩⟩
  · obtain ⟨hit, hcase⟩ := Sol.Tc.GemmIex.tcCase_res hie
    refine ⟨hit, ?_⟩
    rcases hcase with h | ⟨n, Dt, St, z, hn, hc, hl, hr, hs⟩
    · exact .inl h
    · exact .inr (.inl ⟨n, Dt, St, z, hn, hc, hl, hr, hs⟩)
  · obtain ⟨r0, h0, rfl⟩ := Option.map_eq_some_iff.mp hie
    have hp := Sol.Tc.GemmIex.pure_res h0
      (fun t w d a he => by rw [he] at hng; simp at hng) (fun t w ds a he => by rw [he] at hng; simp at hng)
    obtain ⟨hi, hc⟩ := hp
    refine ⟨hi, ?_⟩
    rcases hc with h | h
    · exact .inl h
    · exact .inr (.inr h)

end Sol.TcAnyM.ThreadM
