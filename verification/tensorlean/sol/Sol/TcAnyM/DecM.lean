import Sol.TcAnyS.TCong

/-! # The two K guards for any tile count, by their numbers

The symbolic decision (K a symbol) leaves both K guards open over the range the trace meets, so the
decision for `T` tiles is the one by `T`: the loop guard after `k` increments goes on while `k ≠ T`,
the copy-issue test at counter `c` stops copies once `T ≤ c + 2`. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.Poly Sol.TcKS.GemmRunG

theorem pev_cnt0_none : pev (CT 0) (.app1 (.iun .neg ⟨.s, .w32⟩) tT) = none := by decide

theorem pev_incs_none {C : Ctx} {x : SymTerm} (h : pev C x = none) : ∀ k, pev C (incs k x) = none
  | 0 => h
  | k + 1 => by
    simp only [incs, pev, pev_incs_none h k, Option.bind_eq_bind, Option.bind_none]

theorem decAllG_g45 (k : Nat) : decAllG (g45 k) = none := by
  have h : decOfG 0 (g45 k) = none := by
    simp only [decOfG, g45, cnt]
    rw [pev, pev_incs_none pev_cnt0_none k]; rfl
  simp only [decAllG, h]

set_option maxRecDepth 100000 in
theorem decOfG_g43_range : (List.range 1001).all (fun c => (decOfG 0 (g43 (c + 1))).isNone) = true := by
  decide +kernel

theorem decAllG_g43 {c : Nat} (h1 : 1 ≤ c) (h2 : c ≤ 1001) : decAllG (g43 c) = none := by
  have := List.all_eq_true.mp decOfG_g43_range (c - 1) (List.mem_range.mpr (by omega))
  rw [show c - 1 + 1 = c by omega, Option.isNone_iff_eq_none] at this
  simp only [decAllG, this]

theorem decS_g45 {T k : Nat} (h3 : 3 ≤ T) (h4 : T ≤ 1003) (hk : k ≤ 2000) :
    decS T (g45 k) = some (decide (k ≠ T)) := by
  simp only [decS, decAllG_g45, decK_g45 T k h3 h4 hk]

theorem decS_g43 {T c : Nat} (h3 : 3 ≤ T) (h4 : T ≤ 1003) (h1 : 1 ≤ c) (h2 : c ≤ 1001) :
    decS T (g43 c) = some (decide (T ≤ c + 2)) := by
  simp only [decS, decAllG_g43 h1 h2, decK_g43 T c h3 h4 (by omega)]

end Sol.TcAnyM
