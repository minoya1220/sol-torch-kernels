import Sol.F32WEvalGen

/-! # Address facts for the fp32 `where` kernel's condition

The condition's addresses are its own (one byte per element, row stride `sc` bytes); the other address
and guard terms are the two-input kernel's (`F32WEvalGen.lean`). -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.F32W
open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B PreT PreW envI qW rFacts ptrFacts add64 addc64)
open Sol.IntEval

macro "bndw" : tactic => `(tactic| (refine ⟨?_, ?_⟩ <;> (try simp only [Width.bits]) <;> (try norm_num) <;> omega))

/-- The start of the condition's row. -/
def ShW.Cr (S : ShW) : ℤ := S.c + S.xy.q * S.sc

/-- The condition's launch facts, for one thread's shape. -/
structure PreC (S : ShW) : Prop where
  sc0 : 0 ≤ S.sc
  sc1 : S.sc < 2 ^ 31
  qc : S.xy.q * S.sc < 2 ^ 31
  c0 : 0 ≤ S.c
  c16 : S.c % 16 = 0
  sc4 : S.sc % 4 = 0
  cEnd : S.c + S.xy.q * S.sc + 16 * S.W + 64 < 2 ^ 62

theorem e48 {S : ShW} (h : PreT S.xy) (hc : PreC S) : N.n48.eval (envIW S) = some (S.xy.q * S.sc) := by
  have hq := qW h; have := h.t1; have := hc.sc0; have := hc.sc1; have := hc.qc
  have hqs : 0 ≤ S.xy.q * S.sc := Int.mul_nonneg hq.1 hc.sc0
  have e26' := e26 h
  rw [show N.n48 = .app2 (.mulWide ⟨.s, .w32⟩) N.n26 (.var (.param 48 .w32)) from rfl,
    eval_app2 e26' (by rw [eval_var]; rfl), ev_mulWide32 rfl (by bndw) (by bndw) (by bndw)]

theorem e49 {S : ShW} (h : PreT S.xy) (hc : PreC S) : N.n49.eval (envIW S) = some S.Cr := by
  have hq := qW h
  have hqs : 0 ≤ S.xy.q * S.sc := Int.mul_nonneg hq.1 hc.sc0
  have := hc.cEnd; have := hc.c0; have := h.W1; have hW : S.xy.W = S.W := rfl
  rw [show N.n49 = .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 0 .w64)) N.n48 from rfl,
    eval_app2 (by rw [eval_var]; rfl) (e48 h hc), ev_add (by bndw) (by bndw) (by bndw)]
  rfl

theorem e50 {S : ShW} (h : PreW S.xy) (hc : PreC S) : N.n50.eval (envIW S) = some (S.Cr + 4 * S.xy.r) := by
  have hq := qW h.toPreT; have hr := rFacts h
  have hqs : 0 ≤ S.xy.q * S.sc := Int.mul_nonneg hq.1 hc.sc0
  have := hc.cEnd; have := hc.c0; have := h.W1; have hW : S.xy.W = S.W := rfl
  have hW : S.xy.W = S.W := rfl
  exact add64 rfl (e49 h.toPreT hc) (e39 h) (by unfold ShW.Cr; omega) (by omega) (by unfold ShW.Cr; omega)

theorem e99 {S : ShW} (h : PreW S.xy) (hc : PreC S) : N.n99.eval (envIW S) = some (S.Cr + 4 * S.xy.r + 1) := by
  have hq := qW h.toPreT; have hr := rFacts h
  have hqs : 0 ≤ S.xy.q * S.sc := Int.mul_nonneg hq.1 hc.sc0
  have := hc.cEnd; have := hc.c0; have hW : S.xy.W = S.W := rfl
  exact addc64 rfl (e50 h hc) (by unfold ShW.Cr; omega) (by norm_num) (by unfold ShW.Cr; omega)

theorem e103 {S : ShW} (h : PreW S.xy) (hc : PreC S) : N.n103.eval (envIW S) = some (S.Cr + 4 * S.xy.r + 2) := by
  have hq := qW h.toPreT; have hr := rFacts h
  have hqs : 0 ≤ S.xy.q * S.sc := Int.mul_nonneg hq.1 hc.sc0
  have := hc.cEnd; have := hc.c0; have hW : S.xy.W = S.W := rfl
  exact addc64 rfl (e50 h hc) (by unfold ShW.Cr; omega) (by norm_num) (by unfold ShW.Cr; omega)

theorem e105 {S : ShW} (h : PreW S.xy) (hc : PreC S) : N.n105.eval (envIW S) = some (S.Cr + 4 * S.xy.r + 3) := by
  have hq := qW h.toPreT; have hr := rFacts h
  have hqs : 0 ≤ S.xy.q * S.sc := Int.mul_nonneg hq.1 hc.sc0
  have := hc.cEnd; have := hc.c0; have hW : S.xy.W = S.W := rfl
  exact addc64 rfl (e50 h hc) (by unfold ShW.Cr; omega) (by norm_num) (by unfold ShW.Cr; omega)

theorem nat_and_3 {x : ℕ} (h : x % 4 = 0) : x &&& 3 = 0 := by
  have h1 : (x &&& 3) % 2 ^ 2 = 0 := by
    rw [Nat.and_mod_two_pow]; norm_num [h]
  have h2 : x &&& 3 ≤ 3 := Nat.and_le_right
  omega

/-- The condition's word is 4-byte aligned in a full window: the misaligned branch is not taken. -/
theorem e53 {S : ShW} (h : PreW S.xy) (hc : PreC S) : N.n53.eval (envIW S) = some 0 := by
  have hq := qW h.toPreT; have hr := rFacts h
  have hqs : 0 ≤ S.xy.q * S.sc := Int.mul_nonneg hq.1 hc.sc0
  have := hc.cEnd; have := hc.c0; have := hc.c16; have hW : S.xy.W = S.W := rfl
  have m : (S.xy.q * S.sc) % 4 = 0 := by
    obtain ⟨k, hk⟩ : (4 : ℤ) ∣ S.sc := Int.dvd_of_emod_eq_zero hc.sc4
    rw [hk, show S.xy.q * (4 * k) = 4 * (S.xy.q * k) by ring]; simp
  have hx0 : 0 ≤ S.Cr + 4 * S.xy.r := by unfold ShW.Cr; omega
  have hx4 : (S.Cr + 4 * S.xy.r).toNat % 4 = 0 := by unfold ShW.Cr; omega
  have hx1 : S.Cr + 4 * S.xy.r < 2 ^ 62 := by unfold ShW.Cr; omega
  have hM : N.n52.eval (envIW S) = some 0 := by
    rw [show N.n52 = .app2 (.ibin .and ⟨.b, .w64⟩) N.n50 (.const 3) from rfl,
      eval_app2 (e50 h hc) (eval_const _), ev_and_b (by bndw) (by bndw)]
    rw [show (3 : ℤ).toNat = 3 from rfl, nat_and_3 hx4]; rfl
  rw [show N.n53 = .app2 (.setp .ne ⟨.b, .w64⟩) N.n52 (.const 0) from rfl, eval_app2 hM (eval_const _),
    ev_setp (by bndw) (by bndw)]
  simp [Cmp.eval]

end Sol.F32W
