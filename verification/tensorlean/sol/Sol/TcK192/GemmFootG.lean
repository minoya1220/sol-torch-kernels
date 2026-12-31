import Sol.TcK192.GemmIexG
import Sol.TcK192.GemmTraceG
import Sol.Tc.PolySound

namespace Sol.TcK192.GemmFootG
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.TcK192.GemmRunG Sol.TcK192.GemmPosG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.Poly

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


/-- The copies' cells: not constant source terms, each thread's source a polynomial in
`[0, 2^60 - 16)`, each cell the source plus twice its index. -/
def cpaCellOK : Bool := cpaL.all fun (_, _, S, z) => z == 16 &&
  (match S with | .const _ => false | _ => true) && (List.range 128).all fun t =>
    match pev (CT t) S with
    | some p => decide (0 ≤ (ival Bd p).1) && decide ((ival Bd p).2 + 16 < 2 ^ 60) &&
        (List.range 8).all fun c => c == 0 ||
          pev (CT t) (.app2 (.ibin .add ⟨.b, .w64⟩) S (.const (c * Width.w16.bytes))) == some (add p (const (2 * c)))
    | none => false

set_option maxRecDepth 100000 in
theorem cpaCellOK_ok : cpaCellOK = true := by decide +kernel


/-- The global vector store at `m` steps after place 2600: its address terms polynomials with
values in `[0, 2^60 - 64)`. -/
def stvAt (m : Nat) : Bool :=
  match cstepN Sol.Tc.Gemm.body iex decAllG m (ck 13) with
  | some c => match cdecode Sol.Tc.Gemm.body c with
    | some s => match s.cont with
      | .instr gi :: _ => match iex s.regs gi with
        | some r => r.stvBases.all fun b => decide (b.len * b.width.bytes ≤ 64) &&
            (List.range 128).all fun t =>
            match pev (CT t) b.addr with
            | some p => decide (0 ≤ (ival Bd p).1) && decide ((ival Bd p).2 + 64 < 2 ^ 60)
            | none => false
        | none => false
      | _ => false
    | none => false
  | none => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stvAt_ok : stvAt 30 = true ∧ stvAt 53 = true ∧ stvAt 76 = true ∧ stvAt 96 = true := by decide +kernel


/-- The global vector stores' places. -/
def stvPlOK : Bool := ((Sol.Tc.Gemm.flat Sol.Tc.Gemm.body).all fun g => match g.instr with
    | .stv .global .. => [796, 808, 820, 831].contains g.site | _ => true) &&
  (List.range 2698).all fun k => !([797, 809, 821, 832].contains (tabAt k).1.1) ||
    [2630, 2653, 2676, 2696].contains k

theorem stvPlOK_ok : stvPlOK = true := by decide +kernel

/-! ## From the checks -/

theorem cpa_cell {key : Nat × Nat} {D S : SymTerm} {z : Int} (h : cpaL.lookup key = some (D, S, z)) :
    z = 16 ∧ ∀ t < 128, ∃ p, pev (CT t) S = some p ∧ 0 ≤ (ival Bd p).1 ∧ (ival Bd p).2 + 16 < 2 ^ 60 ∧
      ∀ c < 8, pev (CT t) (vecCellTerm S ⟨.b, .w16⟩ c) = some (if c = 0 then p else add p (const (2 * c))) := by
  have hm := Sol.TcK192.GemmAddrG.lookup_mem h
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

theorem gemmS_late {m : Nat} : gemmS (2600 + m) = (cstepN Sol.Tc.Gemm.body iex decAllG m (ck 13)).bind
    (cdecode Sol.Tc.Gemm.body) := by
  unfold gemmS codedS
  rw [show 2600 + m = 200 * 13 + m by rfl, cstepN_add, reach_ck 13 le_rfl, Option.bind_some]

theorem stv_of {m : Nat} (hm : stvAt m = true) {s : TSt} (hs : gemmS (2600 + m) = some s) {gi : GInstr}
    {rest : List Stmt} (hc : s.cont = .instr gi :: rest) {r : PureExecResult} (hie : iex s.regs gi = some r) :
    ∀ b ∈ r.stvBases, b.len * b.width.bytes ≤ 64 ∧
      ∀ t < 128, ∃ p, pev (CT t) b.addr = some p ∧ 0 ≤ (ival Bd p).1 ∧ (ival Bd p).2 + 64 < 2 ^ 60 := by
  rw [gemmS_late] at hs
  rcases hcs : cstepN Sol.Tc.Gemm.body iex decAllG m (ck 13) with _ | c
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
  have hk4 : k = 2630 ∨ k = 2653 ∨ k = 2676 ∨ k = 2696 := by
    simp at hsite hpl
    omega
  obtain ⟨h8, h31, h54, h74⟩ := stvAt_ok
  rcases hk4 with rfl | rfl | rfl | rfl
  · exact stv_of h8 hs hc hie
  · exact stv_of h31 hs hc hie
  · exact stv_of h54 hs hc hie
  · exact stv_of h74 hs hc hie

end Sol.TcK192.GemmFootG
