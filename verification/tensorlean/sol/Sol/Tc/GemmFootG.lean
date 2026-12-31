import Sol.Tc.GemmIexG
import Sol.Tc.GemmTraceG
import Sol.Tc.PolySound

namespace Sol.Tc.GemmFootG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmPosG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.Poly
open Checks

variable [GK] [Checks]

theorem vec_eq {S : SymTerm} (hS : isTidOnlyIntTerm S = true) (hnc : ∀ z, S ≠ .const z) {c : Nat} (hc : c ≠ 0) :
    vecCellTerm S ⟨.b, .w16⟩ c = .app2 (.ibin .add ⟨.b, .w64⟩) S (.const (c * Width.w16.bytes)) := by
  unfold vecCellTerm
  rw [if_neg hc]
  have hk : ((c * Width.w16.bytes : Nat) : ℤ) ≠ 0 := by simp [Width.bytes]; omega
  cases S with
  | const z => exact absurd rfl (hnc z)
  | unknown => simp [isTidOnlyIntTerm] at hS
  | var v => unfold SymTerm.mk2; split <;> simp_all
  | app1 f a => unfold SymTerm.mk2; split <;> simp_all
  | app2 f a b => unfold SymTerm.mk2; split <;> simp_all
  | app3 f a b d => unfold SymTerm.mk2; split <;> simp_all

/-! ## From the checks -/

theorem cpa_cell {key : Nat × Nat} {D S : SymTerm} {z : Int} (h : cpaL.lookup key = some (D, S, z)) :
    z = 16 ∧ ∀ t < 128, ∃ p, pev (CT t) S = some p ∧ 0 ≤ (ival Bd p).1 ∧ (ival Bd p).2 + 16 < 2 ^ 60 ∧
      ∀ c < 8, pev (CT t) (vecCellTerm S ⟨.b, .w16⟩ c) = some (if c = 0 then p else add p (const (2 * c))) := by
  have hm := Sol.Tc.GemmAddrG.lookup_mem h
  have hok := List.all_eq_true.mp cpaCellOK_ok _ hm
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨hz, hnc⟩, hall⟩ := hok
  have hnc' : ∀ w, S ≠ .const w := by intro w he; rw [he] at hnc; simp at hnc
  refine ⟨hz, fun t ht => ?_⟩
  have := hall t ht
  rcases hx : pev (CT t) S with _ | p
  · rw [hx] at this; cases this
  rw [hx] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq] at this
  obtain ⟨⟨hx0, hxb⟩, hc⟩ := this
  refine ⟨p, rfl, hx0, hxb, fun c hc8 => ?_⟩
  rcases Nat.eq_zero_or_pos c with rfl | hcp
  · simp [vecCellTerm, hx]
  · have hS : isTidOnlyIntTerm S = true ∨ True := Or.inr trivial
    rw [if_neg (by omega)]
    rcases hc c hc8 with h0 | h1
    · omega
    · rw [← h1]
      unfold vecCellTerm
      rw [if_neg (by omega)]
      have hk : ((c * Width.w16.bytes : Nat) : ℤ) ≠ 0 := by simp [Width.bytes]; omega
      cases S with
      | const z => exact absurd rfl (hnc' z)
      | unknown => simp [pev] at hx
      | var v => unfold SymTerm.mk2; split <;> simp_all
      | app1 f a => unfold SymTerm.mk2; split <;> simp_all
      | app2 f a b => unfold SymTerm.mk2; split <;> simp_all
      | app3 f a b d => unfold SymTerm.mk2; split <;> simp_all

theorem gemmS_late {j : Nat} (hj : j ≤ 964) : gemmS (578 * nT + j) =
    (cstepN Sol.Tc.Gemm.body iex decAllG ((578 * nT + j) % 200) (ck ((578 * nT + j) / 200))).bind
      (cdecode Sol.Tc.Gemm.body) := by
  have h : 578 * nT + j = 200 * ((578 * nT + j) / 200) + (578 * nT + j) % 200 := by omega
  unfold gemmS codedS
  conv_lhs => rw [h, cstepN_add, reach_ck _ (Nat.div_le_div_right (by omega)), Option.bind_some]

theorem stv_of {j : Nat} (hj : j ≤ 964) (hm : stvAt j = true) {s : TSt} (hs : gemmS (578 * nT + j) = some s) {gi : GInstr}
    {rest : List Stmt} (hc : s.cont = .instr gi :: rest) {r : PureExecResult} (hie : iex s.regs gi = some r) :
    ∀ b ∈ r.stvBases, b.len * b.width.bytes ≤ 64 ∧
      ∀ t < 128, ∃ p, pev (CT t) b.addr = some p ∧ 0 ≤ (ival Bd p).1 ∧ (ival Bd p).2 + 64 < 2 ^ 60 := by
  rw [gemmS_late hj] at hs
  rcases hcs : cstepN Sol.Tc.Gemm.body iex decAllG ((578 * nT + j) % 200) (ck ((578 * nT + j) / 200)) with _ | c
  · rw [hcs] at hs; cases hs
  rw [hcs, Option.bind_some] at hs
  unfold stvAt at hm
  rw [hcs] at hm
  simp only [hs, hc, hie] at hm
  intro b hb
  have := List.all_eq_true.mp hm b hb
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at this
  refine ⟨this.1, fun t ht => ?_⟩
  have h2 := this.2 t ht
  rcases hx : pev (CT t) b.addr with _ | p
  · rw [hx] at h2; cases h2
  rw [hx] at h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact ⟨p, rfl, h2.1, h2.2⟩

/-- At a global vector store of the trace, the store range's address terms are tid-only, with
values in `[0, 2^60)`. -/
theorem stv_bound {k : Nat} {s : TSt} (hs : gemmS k = some s) {gi : GInstr} {rest : List Stmt}
    (hc : s.cont = .instr gi :: rest) {t w : _} {a : _} {vs : _} (hgi : gi.instr = .stv .global t w a vs)
    {r : PureExecResult} (hie : iex s.regs gi = some r) :
    ∀ b ∈ r.stvBases, b.len * b.width.bytes ≤ 64 ∧
      ∀ t < 128, ∃ p, pev (CT t) b.addr = some p ∧ 0 ≤ (ival Bd p).1 ∧ (ival Bd p).2 + 64 < 2 ^ 60 := by
  obtain ⟨hk, htab, hmem, -⟩ := head_info hs hc
  have hok := stvPlOK_ok
  simp only [stvPlOK, Bool.and_eq_true, List.all_eq_true] at hok
  have hsite := hok.1 gi hmem
  rw [hgi] at hsite
  have hpl := hok.2 k (List.mem_range.mpr hk)
  rw [htab] at hpl
  simp only at hpl
  have hk4 : k = (578 * nT + 896) ∨ k = (578 * nT + 919) ∨ k = (578 * nT + 942) ∨ k = (578 * nT + 962) := by
    simp at hsite hpl
    omega
  obtain ⟨h8, h31, h54, h74⟩ := stvAt_ok
  rcases hk4 with rfl | rfl | rfl | rfl
  · exact stv_of (by decide) h8 hs hc hie
  · exact stv_of (by decide) h31 hs hc hie
  · exact stv_of (by decide) h54 hs hc hie
  · exact stv_of (by decide) h74 hs hc hie

end Sol.Tc.GemmFootG
