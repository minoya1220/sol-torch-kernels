import Sol.T16WEvalGen

/-! # Address facts for the bf16 and fp16 `where` kernels' condition

The condition's addresses are its own (one byte per element, row stride `sc` bytes, eight bytes per
window, read as two 32-bit words); the other address and guard terms are the 16-bit three-input kernel's
(`T16WEvalGen.lean`), but for the last tail element's addresses, given here. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.T16W
open Sol.T16 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B Sh.C PreT PreW envI qW rFacts ptrFacts ptrFactsC add64 addc64)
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
  sc8 : S.sc % 8 = 0
  cEnd : S.c + S.xy.q * S.sc + 16 * S.W + 64 < 2 ^ 62

theorem e50 {S : ShW} (h : PreT S.xy) (hc : PreC S) : N.n50.eval (envIW S) = some (S.xy.q * S.sc) := by
  have hq := qW h; have := h.t1; have := hc.sc0; have := hc.sc1; have := hc.qc
  have hqs : 0 ≤ S.xy.q * S.sc := Int.mul_nonneg hq.1 hc.sc0
  rw [show N.n50 = .app2 (.mulWide ⟨.s, .w32⟩) N.n26 (.var (.param 48 .w32)) from rfl,
    eval_app2 (e26 h) (by rw [eval_var]; rfl), ev_mulWide32 rfl (by bndw) (by bndw) (by bndw)]

theorem e51 {S : ShW} (h : PreT S.xy) (hc : PreC S) : N.n51.eval (envIW S) = some S.Cr := by
  have hq := qW h
  have hqs : 0 ≤ S.xy.q * S.sc := Int.mul_nonneg hq.1 hc.sc0
  have := hc.cEnd; have := hc.c0; have := h.W1; have hW : S.xy.W = S.W := rfl
  rw [show N.n51 = .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 0 .w64)) N.n50 from rfl,
    eval_app2 (by rw [eval_var]; rfl) (e50 h hc), ev_add (by bndw) (by bndw) (by bndw)]
  rfl

theorem e52 {S : ShW} (h : PreW S.xy) (hc : PreC S) : N.n52.eval (envIW S) = some (S.Cr + 8 * S.xy.r) := by
  have hq := qW h.toPreT; have hr := rFacts h
  have hqs : 0 ≤ S.xy.q * S.sc := Int.mul_nonneg hq.1 hc.sc0
  have := hc.cEnd; have := hc.c0; have := h.W1
  have hW : S.xy.W = S.W := rfl
  exact add64 rfl (e51 h.toPreT hc) (e41 h) (by unfold ShW.Cr; omega) (by omega) (by unfold ShW.Cr; omega)

theorem e83 {S : ShW} (h : PreW S.xy) (hc : PreC S) : N.n83.eval (envIW S) = some (S.Cr + 8 * S.xy.r + 4) := by
  have hq := qW h.toPreT; have hr := rFacts h
  have hqs : 0 ≤ S.xy.q * S.sc := Int.mul_nonneg hq.1 hc.sc0
  have := hc.cEnd; have := hc.c0; have hW : S.xy.W = S.W := rfl
  exact addc64 rfl (e52 h hc) (by unfold ShW.Cr; omega) (by norm_num) (by unfold ShW.Cr; omega)

theorem e130 {S : ShW} (h : PreW S.xy) (hc : PreC S) : N.n130.eval (envIW S) = some (S.Cr + 8 * S.xy.r + 1) := by
  have hq := qW h.toPreT; have hr := rFacts h
  have hqs : 0 ≤ S.xy.q * S.sc := Int.mul_nonneg hq.1 hc.sc0
  have := hc.cEnd; have := hc.c0; have hW : S.xy.W = S.W := rfl
  exact addc64 rfl (e52 h hc) (by unfold ShW.Cr; omega) (by norm_num) (by unfold ShW.Cr; omega)

theorem e134 {S : ShW} (h : PreW S.xy) (hc : PreC S) : N.n134.eval (envIW S) = some (S.Cr + 8 * S.xy.r + 2) := by
  have hq := qW h.toPreT; have hr := rFacts h
  have hqs : 0 ≤ S.xy.q * S.sc := Int.mul_nonneg hq.1 hc.sc0
  have := hc.cEnd; have := hc.c0; have hW : S.xy.W = S.W := rfl
  exact addc64 rfl (e52 h hc) (by unfold ShW.Cr; omega) (by norm_num) (by unfold ShW.Cr; omega)

theorem e136 {S : ShW} (h : PreW S.xy) (hc : PreC S) : N.n136.eval (envIW S) = some (S.Cr + 8 * S.xy.r + 3) := by
  have hq := qW h.toPreT; have hr := rFacts h
  have hqs : 0 ≤ S.xy.q * S.sc := Int.mul_nonneg hq.1 hc.sc0
  have := hc.cEnd; have := hc.c0; have hW : S.xy.W = S.W := rfl
  exact addc64 rfl (e52 h hc) (by unfold ShW.Cr; omega) (by norm_num) (by unfold ShW.Cr; omega)

theorem e142 {S : ShW} (h : PreW S.xy) (hc : PreC S) : N.n142.eval (envIW S) = some (S.Cr + 8 * S.xy.r + 5) := by
  have hq := qW h.toPreT; have hr := rFacts h
  have hqs : 0 ≤ S.xy.q * S.sc := Int.mul_nonneg hq.1 hc.sc0
  have := hc.cEnd; have := hc.c0; have hW : S.xy.W = S.W := rfl
  exact addc64 rfl (e52 h hc) (by unfold ShW.Cr; omega) (by norm_num) (by unfold ShW.Cr; omega)

theorem e146 {S : ShW} (h : PreW S.xy) (hc : PreC S) : N.n146.eval (envIW S) = some (S.Cr + 8 * S.xy.r + 6) := by
  have hq := qW h.toPreT; have hr := rFacts h
  have hqs : 0 ≤ S.xy.q * S.sc := Int.mul_nonneg hq.1 hc.sc0
  have := hc.cEnd; have := hc.c0; have hW : S.xy.W = S.W := rfl
  exact addc64 rfl (e52 h hc) (by unfold ShW.Cr; omega) (by norm_num) (by unfold ShW.Cr; omega)

theorem e148 {S : ShW} (h : PreW S.xy) (hc : PreC S) : N.n148.eval (envIW S) = some (S.Cr + 8 * S.xy.r + 7) := by
  have hq := qW h.toPreT; have hr := rFacts h
  have hqs : 0 ≤ S.xy.q * S.sc := Int.mul_nonneg hq.1 hc.sc0
  have := hc.cEnd; have := hc.c0; have hW : S.xy.W = S.W := rfl
  exact addc64 rfl (e52 h hc) (by unfold ShW.Cr; omega) (by norm_num) (by unfold ShW.Cr; omega)

theorem e147 {S : ShW} (h : PreW S.xy) : N.n147.eval (envIW S) = some ((S.xy.P + 16 * S.xy.r) + 14) := by
  have hp := ptrFacts h; have hpc := ptrFactsC h; have hr := rFacts h
  exact addc64 rfl (e74 h) (by omega) (by norm_num) (by omega)

theorem e149 {S : ShW} (h : PreW S.xy) : N.n149.eval (envIW S) = some ((S.xy.B + 16 * S.xy.r) + 14) := by
  have hp := ptrFacts h; have hpc := ptrFactsC h; have hr := rFacts h
  exact addc64 rfl (e62 h) (by omega) (by norm_num) (by omega)

theorem e150 {S : ShW} (h : PreW S.xy) : N.n150.eval (envIW S) = some ((S.xy.C + 16 * S.xy.r) + 14) := by
  have hp := ptrFacts h; have hpc := ptrFactsC h; have hr := rFacts h
  exact addc64 rfl (e71 h) (by omega) (by norm_num) (by omega)

theorem nat_and_7 {x : ℕ} (h : x % 8 = 0) : x &&& 7 = 0 := by
  have h1 : (x &&& 7) % 2 ^ 3 = 0 := by
    rw [Nat.and_mod_two_pow]; norm_num [h]
  have h2 : x &&& 7 ≤ 7 := Nat.and_le_right
  omega

/-- The condition's two words are 8-byte aligned in a full window: the misaligned branch is not taken. -/
theorem e55 {S : ShW} (h : PreW S.xy) (hc : PreC S) : N.n55.eval (envIW S) = some 0 := by
  have hq := qW h.toPreT; have hr := rFacts h
  have hqs : 0 ≤ S.xy.q * S.sc := Int.mul_nonneg hq.1 hc.sc0
  have := hc.cEnd; have := hc.c0; have := hc.c16; have hW : S.xy.W = S.W := rfl
  have m : (S.xy.q * S.sc) % 8 = 0 := by
    obtain ⟨k, hk⟩ : (8 : ℤ) ∣ S.sc := Int.dvd_of_emod_eq_zero hc.sc8
    rw [hk, show S.xy.q * (8 * k) = 8 * (S.xy.q * k) by ring]; simp
  have hx0 : 0 ≤ S.Cr + 8 * S.xy.r := by unfold ShW.Cr; omega
  have hx4 : (S.Cr + 8 * S.xy.r).toNat % 8 = 0 := by unfold ShW.Cr; omega
  have hx1 : S.Cr + 8 * S.xy.r < 2 ^ 62 := by unfold ShW.Cr; omega
  have hM : N.n54.eval (envIW S) = some 0 := by
    rw [show N.n54 = .app2 (.ibin .and ⟨.b, .w64⟩) N.n52 (.const 7) from rfl,
      eval_app2 (e52 h hc) (eval_const _), ev_and_b (by bndw) (by bndw)]
    rw [show (7 : ℤ).toNat = 7 from rfl, nat_and_7 hx4]; rfl
  rw [show N.n55 = .app2 (.setp .ne ⟨.b, .w64⟩) N.n54 (.const 0) from rfl, eval_app2 hM (eval_const _),
    ev_setp (by bndw) (by bndw)]
  simp [Cmp.eval]

end Sol.T16W
