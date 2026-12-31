import Sol.Tc.GemmIexE
import Sol.Tc.GemmInstrG

/-! # The copies' source cells and the global stores' ranges (edge launch)

As `Sol.Tc.GemmInstrG`: each copy's source cells are its source plus twice their index, within
`[0, 2^60)`, and each global vector store's range is within `[0, 2^60)` (checked by the kernel on
every choice's tail, where the stores are). -/

namespace Sol.Tc.GemmFootE
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.Tc.GemmRunE Sol.Tc.GemmPosE
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.Poly
open Sol.Tc.GemmRunG (GK nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open Checks (nT_ge nT_le KK_eq nH_le)
open ChecksE

variable [GK] [Checks] [GKE] [ChecksE]

theorem cpa_cell {key : Nat × Nat} {D S P : SymTerm} (h : cpaSL.lookup key = some (D, S, P)) :
    ∀ t < 128, ∃ p, pev (CT t) S = some p ∧ 0 ≤ (ival Bd p).1 ∧ (ival Bd p).2 + 16 < 2 ^ 60 ∧
      ∀ c < 8, pev (CT t) (vecCellTerm S ⟨.b, .w16⟩ c) = some (if c = 0 then p else add p (const (2 * c))) := by
  have hm := Sol.Tc.GemmAddrG.lookup_mem h
  have hok := List.all_eq_true.mp cpaCellOK_ok _ hm
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
  obtain ⟨hnc, hall⟩ := hok
  have hnc' : ∀ w, S ≠ .const w := by intro w he; rw [he] at hnc; simp at hnc
  intro t ht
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
  · rw [if_neg (by omega)]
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

theorem walk_at {dec : SymTerm → Option Bool} : ∀ (n : Nat) (c : CSt), walk dec n c = true →
    ∀ j ≤ n, ∀ c' s, cstepN Sol.Tc.Gemm.body iex dec j c = some c' → cdecode Sol.Tc.Gemm.body c' = some s →
      stvOK1 s = true
  | 0, c, h, j, hj, c', s, hc, hs => by
    have : j = 0 := by omega
    subst this
    simp only [cstepN, Option.some.injEq] at hc; subst hc
    simp only [walk, hs, Option.map_some, Option.getD_some] at h; exact h
  | n + 1, c, h, j, hj, c', s, hc, hs => by
    simp only [walk, Bool.and_eq_true] at h
    rcases j with _ | j
    · simp only [cstepN, Option.some.injEq] at hc; subst hc
      have := h.1; simp only [hs, Option.map_some, Option.getD_some] at this; exact this
    · simp only [cstepN] at hc
      rcases ht : ctstep Sol.Tc.Gemm.body iex dec c with _ | ⟨c1, r1⟩
      · rw [ht] at hc; cases hc
      rw [ht] at hc h
      exact walk_at n c1 h.2 j (by omega) c' s hc hs

theorem gemmSV_tail (m j : Nat) : gemmSV m (kE + j) = (cstepN Sol.Tc.Gemm.body iex (decV m) j cEndLE).bind
    (cdecode Sol.Tc.Gemm.body) := by
  unfold gemmSV codedS
  rw [cstepN_add, cstepN_ext (decV_ext m) kE gemm_run.1, Option.bind_some]

/-- At a global vector store of a choice's trace, the store ranges' address terms are
polynomials with values in `[0, 2^60)`. -/
theorem stv_bound {m : Nat} (hm : m < 16) {k : Nat} {s : TSt} (hs : gemmSV m k = some s) {gi : GInstr}
    {rest : List Stmt} (hc : s.cont = .instr gi :: rest) {t w : _} {a : _} {vs : _}
    (hgi : gi.instr = .stv .global t w a vs) {r : PureExecResult} (hie : iex s.regs gi = some r) :
    ∀ b ∈ r.stvBases, b.len * b.width.bytes ≤ 64 ∧
      ∀ t < 128, ∃ p, pev (CT t) b.addr = some p ∧ 0 ≤ (ival Bd p).1 ∧ (ival Bd p).2 + 64 < 2 ^ 60 := by
  obtain ⟨hk, htab, hmem, -⟩ := head_info hm hs hc
  by_cases hkE : k < kE
  · exfalso
    have hok := Checks.stvPlOK_ok
    simp only [Sol.Tc.GemmInstrG.stvPlOK, Bool.and_eq_true, List.all_eq_true] at hok
    have hsite := hok.1 gi hmem
    rw [hgi] at hsite
    have hpl := hok.2 k (List.mem_range.mpr (by omega))
    rw [← Sol.Tc.GemmBridgeE.tabAt_eq' m hkE, htab] at hpl
    simp only at hpl
    simp at hsite hpl
    omega
  · have hst : stvOK1 s = true := by
      rw [show k = kE + (k - kE) by omega, gemmSV_tail] at hs
      rcases hcs : cstepN Sol.Tc.Gemm.body iex (decV m) (k - kE) cEndLE with _ | c
      · rw [hcs] at hs; cases hs
      rw [hcs, Option.bind_some] at hs
      have hw := List.all_eq_true.mp stvTailOK_ok m (List.mem_range.mpr hm)
      exact walk_at _ _ hw (k - kE) (by simp only [endV] at hk; omega) c s hcs hs
    simp only [stvOK1, hc, hgi, hie] at hst
    intro b hb
    have := List.all_eq_true.mp hst b hb
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at this
    refine ⟨this.1, fun t ht => ?_⟩
    have h2 := this.2 t ht
    rcases hx : pev (CT t) b.addr with _ | p
    · rw [hx] at h2; cases h2
    rw [hx] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact ⟨p, rfl, h2.1, h2.2⟩

end Sol.Tc.GemmFootE
