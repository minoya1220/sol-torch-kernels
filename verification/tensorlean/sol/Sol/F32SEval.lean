import Sol.F32SNodes
import Sol.F32UEval

/-! # Address facts for the fp32 one-input kernel with a strided input

The kernel computes its output addresses and branch guards with the same instructions as the
contiguous one-input kernel (`F32UEval.lean`), so those terms evaluate exactly like that kernel's
(`rfl`) and its lemmas carry over. Shapes are `F32.Sh` with the output in every pointer field
(`a = b = o`, `sa = sb = so`), so only the output's alignment is assumed; the input's pointer `a`, row
stride `sa` and element step `ss` are separate arguments of the valuation `envIS`. Element `k` of the
thread's row is read at `A + 4 (k ss)`, where `A = a + 4 q sa`; the lemmas `e64` to `e98` prove it for
each read. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.F32S
open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P PreT PreW qW rFacts ptrFacts envI)
open Sol.F32U (envIU)
open IntEval

/-- The strided kernel's integer valuation: the input's pointer, row stride and element step from the
arguments, everything else as in the contiguous one-input kernel. -/
def envIS (s : Sh) (a sa ss : ℤ) : Var → Option ℤ
  | .tid => some s.tid
  | .sreg .ctaidX => some s.cx
  | .param 0 .w64 => some a
  | .param 8 .w64 => some s.o
  | .param 16 .w32 => some s.n
  | .param 20 .w32 => some s.W
  | .param 24 .w32 => some s.T
  | .param 32 .w32 => some sa
  | .param 36 .w32 => some s.so
  | .param 40 .w32 => some ss
  | _ => none

theorem t0 (s : Sh) (a sa ss : ℤ) : N.n0.eval (envIS s a sa ss) = F32U.N.n0.eval (envIU s) := rfl
theorem t1 (s : Sh) (a sa ss : ℤ) : N.n1.eval (envIS s a sa ss) = F32U.N.n1.eval (envIU s) := rfl
theorem t2 (s : Sh) (a sa ss : ℤ) : N.n2.eval (envIS s a sa ss) = F32U.N.n2.eval (envIU s) := rfl
theorem t3 (s : Sh) (a sa ss : ℤ) : N.n3.eval (envIS s a sa ss) = F32U.N.n3.eval (envIU s) := rfl
theorem t4 (s : Sh) (a sa ss : ℤ) : N.n4.eval (envIS s a sa ss) = F32U.N.n4.eval (envIU s) := rfl
theorem t5 (s : Sh) (a sa ss : ℤ) : N.n5.eval (envIS s a sa ss) = F32U.N.n5.eval (envIU s) := rfl
theorem t6 (s : Sh) (a sa ss : ℤ) : N.n6.eval (envIS s a sa ss) = F32U.N.n6.eval (envIU s) := rfl
theorem t7 (s : Sh) (a sa ss : ℤ) : N.n7.eval (envIS s a sa ss) = F32U.N.n7.eval (envIU s) := rfl
theorem t8 (s : Sh) (a sa ss : ℤ) : N.n8.eval (envIS s a sa ss) = F32U.N.n8.eval (envIU s) := rfl
theorem t9 (s : Sh) (a sa ss : ℤ) : N.n9.eval (envIS s a sa ss) = F32U.N.n9.eval (envIU s) := rfl
theorem t10 (s : Sh) (a sa ss : ℤ) : N.n10.eval (envIS s a sa ss) = F32U.N.n10.eval (envIU s) := rfl
theorem t11 (s : Sh) (a sa ss : ℤ) : N.n11.eval (envIS s a sa ss) = F32U.N.n11.eval (envIU s) := rfl
theorem t12 (s : Sh) (a sa ss : ℤ) : N.n12.eval (envIS s a sa ss) = F32U.N.n12.eval (envIU s) := rfl
theorem t13 (s : Sh) (a sa ss : ℤ) : N.n13.eval (envIS s a sa ss) = F32U.N.n13.eval (envIU s) := rfl
theorem t14 (s : Sh) (a sa ss : ℤ) : N.n14.eval (envIS s a sa ss) = F32U.N.n14.eval (envIU s) := rfl
theorem t15 (s : Sh) (a sa ss : ℤ) : N.n15.eval (envIS s a sa ss) = F32U.N.n15.eval (envIU s) := rfl
theorem t16 (s : Sh) (a sa ss : ℤ) : N.n16.eval (envIS s a sa ss) = F32U.N.n16.eval (envIU s) := rfl
theorem t17 (s : Sh) (a sa ss : ℤ) : N.n17.eval (envIS s a sa ss) = F32U.N.n17.eval (envIU s) := rfl
theorem t18 (s : Sh) (a sa ss : ℤ) : N.n18.eval (envIS s a sa ss) = F32U.N.n18.eval (envIU s) := rfl
theorem t19 (s : Sh) (a sa ss : ℤ) : N.n19.eval (envIS s a sa ss) = F32U.N.n19.eval (envIU s) := rfl
theorem t20 (s : Sh) (a sa ss : ℤ) : N.n20.eval (envIS s a sa ss) = F32U.N.n20.eval (envIU s) := rfl
theorem t21 (s : Sh) (a sa ss : ℤ) : N.n21.eval (envIS s a sa ss) = F32U.N.n21.eval (envIU s) := rfl
theorem t22 (s : Sh) (a sa ss : ℤ) : N.n22.eval (envIS s a sa ss) = F32U.N.n22.eval (envIU s) := rfl
theorem t23 (s : Sh) (a sa ss : ℤ) : N.n23.eval (envIS s a sa ss) = F32U.N.n23.eval (envIU s) := rfl
theorem t24 (s : Sh) (a sa ss : ℤ) : N.n24.eval (envIS s a sa ss) = F32U.N.n24.eval (envIU s) := rfl
theorem t25 (s : Sh) (a sa ss : ℤ) : N.n25.eval (envIS s a sa ss) = F32U.N.n25.eval (envIU s) := rfl
theorem t26 (s : Sh) (a sa ss : ℤ) : N.n26.eval (envIS s a sa ss) = F32U.N.n26.eval (envIU s) := rfl
theorem t27 (s : Sh) (a sa ss : ℤ) : N.n27.eval (envIS s a sa ss) = F32U.N.n27.eval (envIU s) := rfl
theorem t28 (s : Sh) (a sa ss : ℤ) : N.n28.eval (envIS s a sa ss) = F32U.N.n28.eval (envIU s) := rfl
theorem t29 (s : Sh) (a sa ss : ℤ) : N.n29.eval (envIS s a sa ss) = F32U.N.n29.eval (envIU s) := rfl
theorem t30 (s : Sh) (a sa ss : ℤ) : N.n30.eval (envIS s a sa ss) = F32U.N.n30.eval (envIU s) := rfl
theorem t31 (s : Sh) (a sa ss : ℤ) : N.n31.eval (envIS s a sa ss) = F32U.N.n31.eval (envIU s) := rfl
theorem t32 (s : Sh) (a sa ss : ℤ) : N.n32.eval (envIS s a sa ss) = F32U.N.n32.eval (envIU s) := rfl
theorem t33 (s : Sh) (a sa ss : ℤ) : N.n33.eval (envIS s a sa ss) = F32U.N.n33.eval (envIU s) := rfl
theorem t34 (s : Sh) (a sa ss : ℤ) : N.n34.eval (envIS s a sa ss) = F32U.N.n34.eval (envIU s) := rfl
theorem t35 (s : Sh) (a sa ss : ℤ) : N.n35.eval (envIS s a sa ss) = F32U.N.n35.eval (envIU s) := rfl
theorem t36 (s : Sh) (a sa ss : ℤ) : N.n36.eval (envIS s a sa ss) = F32U.N.n36.eval (envIU s) := rfl
theorem t37 (s : Sh) (a sa ss : ℤ) : N.n37.eval (envIS s a sa ss) = F32U.N.n37.eval (envIU s) := rfl
theorem t38 (s : Sh) (a sa ss : ℤ) : N.n38.eval (envIS s a sa ss) = F32U.N.n38.eval (envIU s) := rfl
theorem t39 (s : Sh) (a sa ss : ℤ) : N.n39.eval (envIS s a sa ss) = F32U.N.n39.eval (envIU s) := rfl
theorem t40 (s : Sh) (a sa ss : ℤ) : N.n40.eval (envIS s a sa ss) = F32U.N.n40.eval (envIU s) := rfl
theorem t41 (s : Sh) (a sa ss : ℤ) : N.n41.eval (envIS s a sa ss) = F32U.N.n41.eval (envIU s) := rfl
theorem t42 (s : Sh) (a sa ss : ℤ) : N.n42.eval (envIS s a sa ss) = F32U.N.n42.eval (envIU s) := rfl
theorem t43 (s : Sh) (a sa ss : ℤ) : N.n43.eval (envIS s a sa ss) = F32U.N.n43.eval (envIU s) := rfl
theorem t44 (s : Sh) (a sa ss : ℤ) : N.n44.eval (envIS s a sa ss) = F32U.N.n44.eval (envIU s) := rfl
theorem t45 (s : Sh) (a sa ss : ℤ) : N.n45.eval (envIS s a sa ss) = F32U.N.n45.eval (envIU s) := rfl
theorem t46 (s : Sh) (a sa ss : ℤ) : N.n46.eval (envIS s a sa ss) = F32U.N.n51.eval (envIU s) := rfl
theorem t47 (s : Sh) (a sa ss : ℤ) : N.n47.eval (envIS s a sa ss) = F32U.N.n56.eval (envIU s) := rfl
theorem t48 (s : Sh) (a sa ss : ℤ) : N.n48.eval (envIS s a sa ss) = F32U.N.n53.eval (envIU s) := rfl
theorem t49 (s : Sh) (a sa ss : ℤ) : N.n49.eval (envIS s a sa ss) = F32U.N.n57.eval (envIU s) := rfl
theorem t50 (s : Sh) (a sa ss : ℤ) : N.n50.eval (envIS s a sa ss) = F32U.N.n58.eval (envIU s) := rfl
theorem t51 (s : Sh) (a sa ss : ℤ) : N.n51.eval (envIS s a sa ss) = F32U.N.n59.eval (envIU s) := rfl
theorem t52 (s : Sh) (a sa ss : ℤ) : N.n52.eval (envIS s a sa ss) = F32U.N.n60.eval (envIU s) := rfl
theorem t53 (s : Sh) (a sa ss : ℤ) : N.n53.eval (envIS s a sa ss) = F32U.N.n61.eval (envIU s) := rfl
theorem t54 (s : Sh) (a sa ss : ℤ) : N.n54.eval (envIS s a sa ss) = F32U.N.n62.eval (envIU s) := rfl
theorem t69 (s : Sh) (a sa ss : ℤ) : N.n69.eval (envIS s a sa ss) = F32U.N.n64.eval (envIU s) := rfl
theorem t70 (s : Sh) (a sa ss : ℤ) : N.n70.eval (envIS s a sa ss) = F32U.N.n65.eval (envIU s) := rfl
theorem t71 (s : Sh) (a sa ss : ℤ) : N.n71.eval (envIS s a sa ss) = F32U.N.n66.eval (envIU s) := rfl
theorem t72 (s : Sh) (a sa ss : ℤ) : N.n72.eval (envIS s a sa ss) = F32U.N.n67.eval (envIU s) := rfl
theorem t73 (s : Sh) (a sa ss : ℤ) : N.n73.eval (envIS s a sa ss) = F32U.N.n68.eval (envIU s) := rfl
theorem t74 (s : Sh) (a sa ss : ℤ) : N.n74.eval (envIS s a sa ss) = F32U.N.n69.eval (envIU s) := rfl
theorem t75 (s : Sh) (a sa ss : ℤ) : N.n75.eval (envIS s a sa ss) = F32U.N.n70.eval (envIU s) := rfl
theorem t76 (s : Sh) (a sa ss : ℤ) : N.n76.eval (envIS s a sa ss) = F32U.N.n71.eval (envIU s) := rfl
theorem t77 (s : Sh) (a sa ss : ℤ) : N.n77.eval (envIS s a sa ss) = F32U.N.n72.eval (envIU s) := rfl
theorem t78 (s : Sh) (a sa ss : ℤ) : N.n78.eval (envIS s a sa ss) = F32U.N.n73.eval (envIU s) := rfl
theorem t79 (s : Sh) (a sa ss : ℤ) : N.n79.eval (envIS s a sa ss) = F32U.N.n74.eval (envIU s) := rfl
theorem t80 (s : Sh) (a sa ss : ℤ) : N.n80.eval (envIS s a sa ss) = F32U.N.n75.eval (envIU s) := rfl
theorem t81 (s : Sh) (a sa ss : ℤ) : N.n81.eval (envIS s a sa ss) = F32U.N.n76.eval (envIU s) := rfl
theorem t82 (s : Sh) (a sa ss : ℤ) : N.n82.eval (envIS s a sa ss) = F32U.N.n77.eval (envIU s) := rfl
theorem t83 (s : Sh) (a sa ss : ℤ) : N.n83.eval (envIS s a sa ss) = F32U.N.n78.eval (envIU s) := rfl
theorem t84 (s : Sh) (a sa ss : ℤ) : N.n84.eval (envIS s a sa ss) = F32U.N.n79.eval (envIU s) := rfl
theorem t85 (s : Sh) (a sa ss : ℤ) : N.n85.eval (envIS s a sa ss) = F32U.N.n80.eval (envIU s) := rfl
theorem t86 (s : Sh) (a sa ss : ℤ) : N.n86.eval (envIS s a sa ss) = F32U.N.n81.eval (envIU s) := rfl
theorem t87 (s : Sh) (a sa ss : ℤ) : N.n87.eval (envIS s a sa ss) = F32U.N.n82.eval (envIU s) := rfl
theorem t91 (s : Sh) (a sa ss : ℤ) : N.n91.eval (envIS s a sa ss) = F32U.N.n84.eval (envIU s) := rfl
theorem t95 (s : Sh) (a sa ss : ℤ) : N.n95.eval (envIS s a sa ss) = F32U.N.n85.eval (envIU s) := rfl

/-! The contiguous kernel's lemmas, carried over. -/
theorem e6 {s : Sh} (h : PreT s) (a sa ss : ℤ) : N.n6.eval (envIS s a sa ss) = some (if s.T ≤ s.t then 1 else 0) :=
  (t6 s a sa ss).trans (F32U.e6 h)
theorem e26 {s : Sh} (h : PreT s) (a sa ss : ℤ) : N.n26.eval (envIS s a sa ss) = some s.q :=
  (t26 s a sa ss).trans ((F32U.t26 s).trans (F32.e26 h))
theorem e39 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n39.eval (envIS s a sa ss) = some (4 * s.r) :=
  (t39 s a sa ss).trans ((F32U.t39 s).trans (F32.e39 h))
theorem e45 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n45.eval (envIS s a sa ss) = some (if s.n < 4 * s.r + 4 then 1 else 0) :=
  (t45 s a sa ss).trans (F32U.e45 h)
theorem e47 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n47.eval (envIS s a sa ss) = some (s.P + 16 * s.r) :=
  (t47 s a sa ss).trans (F32U.e56 h)
theorem e51 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n51.eval (envIS s a sa ss) = some (s.P + 16 * s.r) :=
  (t51 s a sa ss).trans (F32U.e59 h)
theorem e52 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n52.eval (envIS s a sa ss) = some ((s.P + 16 * s.r) + 4) :=
  (t52 s a sa ss).trans (F32U.e60 h)
theorem e53 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n53.eval (envIS s a sa ss) = some ((s.P + 16 * s.r) + 8) :=
  (t53 s a sa ss).trans (F32U.e61 h)
theorem e54 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n54.eval (envIS s a sa ss) = some ((s.P + 16 * s.r) + 12) :=
  (t54 s a sa ss).trans (F32U.e62 h)
theorem e70 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n70.eval (envIS s a sa ss) = some (if s.n ≤ 4 * s.r then 1 else 0) :=
  (t70 s a sa ss).trans (F32U.e65 h)
theorem e75 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n75.eval (envIS s a sa ss) = some (if s.n ≤ 4 * s.r + 1 then 1 else 0) :=
  (t75 s a sa ss).trans (F32U.e70 h)
theorem e80 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n80.eval (envIS s a sa ss) = some (if s.n ≤ 4 * s.r + 2 then 1 else 0) :=
  (t80 s a sa ss).trans (F32U.e75 h)
theorem e86 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n86.eval (envIS s a sa ss) = some (if s.n ≤ 4 * s.r + 3 then 1 else 0) :=
  (t86 s a sa ss).trans (F32U.e81 h)
theorem e87 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n87.eval (envIS s a sa ss) = some ((s.P + 16 * s.r) + 4) :=
  (t87 s a sa ss).trans (F32U.e82 h)
theorem e91 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n91.eval (envIS s a sa ss) = some ((s.P + 16 * s.r) + 8) :=
  (t91 s a sa ss).trans (F32U.e84 h)
theorem e95 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n95.eval (envIS s a sa ss) = some ((s.P + 16 * s.r) + 12) :=
  (t95 s a sa ss).trans (F32U.e85 h)

/-! ## The strided input -/

/-- What the input needs: pointer, row stride and element step nonnegative, everything fits. -/
structure PreS (s : Sh) (a sa ss : ℤ) : Prop where
  a0 : 0 ≤ a
  sa0 : 0 ≤ sa
  sa1 : sa < 2 ^ 31
  ss0 : 0 ≤ ss
  ss1 : ss < 2 ^ 31
  qa : s.q * sa < 2 ^ 31
  aEnd : a + 4 * (s.q * sa) + 4 * ((4 * s.W) * ss) + 64 < 2 ^ 62

/-- The start of the thread's input row. -/
def Sh.AS (s : Sh) (a sa : ℤ) : ℤ := a + 4 * (s.q * sa)

theorem e59 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n59.eval (envIS s a sa ss) = some (Sh.AS s a sa) := by
  have hT := h.toPreT; have := hT.W1; have := hT.W2; have hqq := qW hT; have := hT.t1
  have hqs : 0 ≤ s.q * sa := Int.mul_nonneg hqq.1 hs.sa0
  have := hs.sa0; have := hs.sa1; have := hs.qa; have := hs.aEnd; have := hs.a0
  have h4 : 0 ≤ 4 * ((4 * s.W) * ss) := by have := hs.ss0; positivity
  have hm4 : s.q * sa * 4 = 4 * (s.q * sa) := by ring
  have hMe : N.n57.eval (envIS s a sa ss) = some (s.q * sa) := by
    rw [show N.n57 = .app2 (.ibin .mulLo ⟨.s, .w32⟩) N.n26 N.n56 from rfl, eval_app2 (e26 hT a sa ss) rfl,
      ev_mulLo (by bnd) (by bnd) (by bnd)]
  have hWe : N.n58.eval (envIS s a sa ss) = some (s.q * sa * 4) := by
    rw [show N.n58 = .app2 (.mulWide ⟨.s, .w32⟩) N.n57 (.const 4) from rfl, eval_app2 hMe (eval_const _),
      ev_mulWide32 rfl (by bnd) (by bnd) (by bnd)]
  rw [show N.n59 = .app2 (.ibin .add ⟨.s, .w64⟩) N.n55 N.n58 from rfl, eval_app2 rfl hWe,
    ev_add (by bnd) (by bnd) (by bnd)]
  unfold Sh.AS; congr 1; ring

theorem e61 {s : Sh} {a sa ss : ℤ} (hs : PreS s a sa ss) : N.n61.eval (envIS s a sa ss) = some ss := by
  have := hs.ss0; have := hs.ss1
  rw [show N.n61 = .app1 (.cvt true .w32 true .w64 .w64) N.n60 from rfl, eval_app1 rfl (by simp),
    ev_cvt_s32_s64 (by bnd)]

/-- A strided read: `base + 4 (k ss)` from `k`, the 64-bit element step and the row base. -/
theorem strAddr {env : Var → Option ℤ} {nK nC nM nS nB nP : SymTerm} {k ss base : ℤ}
    (hK : nK.eval env = some k) (hC : nC.eval env = some ss) (hB : nB.eval env = some base)
    (hM : nM = .app2 (.ibin .mulLo ⟨.s, .w64⟩) nK nC)
    (hS : nS = .app2 (.shl ⟨.b, .w64⟩) nM (.const ((2 : ℕ) : ℤ)))
    (hP : nP = .app2 (.ibin .add ⟨.s, .w64⟩) nB nS)
    (hk : 0 ≤ k) (hk1 : k < 2 ^ 31) (hss : 0 ≤ ss) (hs1 : ss < 2 ^ 31) (hb : 0 ≤ base)
    (hend : base + 4 * (k * ss) < 2 ^ 62) :
    nP.eval env = some (base + 4 * (k * ss)) := by
  have hks : 0 ≤ k * ss := Int.mul_nonneg hk hss
  have hk4 : k * ss * 2 ^ 2 = 4 * (k * ss) := by ring
  have hMe : nM.eval env = some (k * ss) := by
    rw [hM, eval_app2 hK hC, ev_mulLo (by bnd) (by bnd) (by bnd)]
  have hSe : nS.eval env = some (k * ss * 2 ^ 2) := by
    rw [hS, eval_app2 hMe (eval_const _), ev_shl 2 (by decide) (by bnd)]
  rw [hP, eval_app2 hB hSe, ev_add (by bnd) (by bnd) (by bnd)]
  congr 1; ring

theorem strFacts {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    0 ≤ Sh.AS s a sa ∧ 0 ≤ s.r ∧ s.r < s.W ∧ 0 ≤ ss ∧
      Sh.AS s a sa + 4 * ((4 * s.W) * ss) + 64 < 2 ^ 62 := by
  have hT := h.toPreT; have hqq := qW hT; have hr := rFacts h
  have hqs : 0 ≤ s.q * sa := Int.mul_nonneg hqq.1 hs.sa0
  have := hs.aEnd; have := hs.a0
  exact ⟨by unfold Sh.AS; omega, hr.1, hr.2, hs.ss0, by unfold Sh.AS; omega⟩

/-- `j ss ≤ (4 W) ss` for the element offsets `j ≤ 4 W`. -/
theorem stepLe {W ss j : ℤ} (hj : j ≤ 4 * W) (hss : 0 ≤ ss) : 4 * (j * ss) ≤ 4 * ((4 * W) * ss) := by
  have := Int.mul_le_mul_of_nonneg_right hj hss; omega

theorem e64 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n64.eval (envIS s a sa ss) = some (Sh.AS s a sa + 4 * ((4 * s.r) * ss)) := by
  obtain ⟨hA, hr0, hrW, hss, hend⟩ := strFacts h hs
  have := stepLe (W := s.W) (j := 4 * s.r) (by omega) hss
  have := h.toPreT.W2; have := hs.ss1
  exact strAddr (e39 h a sa ss) (e61 hs) (e59 h hs) rfl rfl rfl (by omega) (by omega) hss (by omega) hA (by omega)

theorem e65 {s : Sh} {a sa ss : ℤ} (hs : PreS s a sa ss) : N.n65.eval (envIS s a sa ss) = some (ss * 4) := by
  have := hs.ss0; have := hs.ss1
  rw [show N.n65 = .app2 (.mulWide ⟨.s, .w32⟩) N.n60 (.const 4) from rfl, eval_app2 rfl (eval_const _),
    ev_mulWide32 rfl (by bnd) (by bnd) (by bnd)]

/-- The next element of the vector path's reads: one step `4 ss` on. -/
theorem stepNext {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) {nA nB : SymTerm} {j : ℤ}
    (hB : nB = .app2 (.ibin .add ⟨.s, .w64⟩) nA N.n65) (hj0 : 0 ≤ j) (hj : j + 1 ≤ 4 * s.r + 3)
    (hA : nA.eval (envIS s a sa ss) = some (Sh.AS s a sa + 4 * (j * ss))) :
    nB.eval (envIS s a sa ss) = some (Sh.AS s a sa + 4 * ((j + 1) * ss)) := by
  obtain ⟨hA0, hr0, hrW, hss, hend⟩ := strFacts h hs
  have := stepLe (W := s.W) (j := j + 1) (by omega) hss
  have := Int.mul_nonneg hj0 hss
  have hj1 : (j + 1) * ss = j * ss + ss := by ring
  have := hs.ss1
  rw [hB, eval_app2 hA (e65 hs), ev_add (by bnd) (by bnd) (by bnd)]
  congr 1; ring

theorem e66 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n66.eval (envIS s a sa ss) = some (Sh.AS s a sa + 4 * ((4 * s.r + 1) * ss)) := by
  have hr := rFacts h
  exact stepNext h hs (nA := N.n64) rfl (by omega) (by omega) (e64 h hs)
theorem e67 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n67.eval (envIS s a sa ss) = some (Sh.AS s a sa + 4 * ((4 * s.r + 2) * ss)) := by
  have hr := rFacts h
  have := stepNext h hs (nA := N.n66) (nB := N.n67) rfl (by omega) (by omega) (e66 h hs)
  rw [this]; congr 2; ring
theorem e68 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n68.eval (envIS s a sa ss) = some (Sh.AS s a sa + 4 * ((4 * s.r + 3) * ss)) := by
  have hr := rFacts h
  have := stepNext h hs (nA := N.n67) (nB := N.n68) rfl (by omega) (by omega) (e67 h hs)
  rw [this]; congr 2; ring

theorem eK {s : Sh} (h : PreW s) {a sa ss : ℤ} {nK : SymTerm} {c : ℤ}
    (hK : nK = .app2 (.ibin .add ⟨.s, .w64⟩) N.n39 (.const c)) (hc : 0 ≤ c) (hc3 : c ≤ 3) :
    nK.eval (envIS s a sa ss) = some (4 * s.r + c) := by
  have hr := rFacts h; have := h.toPreT.W2
  rw [hK, eval_app2 (e39 h a sa ss) (eval_const _), ev_add (by bnd) (by bnd) (by bnd)]

theorem e90 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n90.eval (envIS s a sa ss) = some (Sh.AS s a sa + 4 * ((4 * s.r + 1) * ss)) := by
  obtain ⟨hA, hr0, hrW, hss, hend⟩ := strFacts h hs
  have := stepLe (W := s.W) (j := 4 * s.r + 1) (by omega) hss
  exact strAddr (eK h (nK := N.n73) rfl (by norm_num) (by norm_num)) (e61 hs) (e59 h hs) rfl rfl rfl
    (by omega) (by have := h.toPreT.W2; omega) hss (by have := hs.ss1; omega) hA (by omega)
theorem e94 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n94.eval (envIS s a sa ss) = some (Sh.AS s a sa + 4 * ((4 * s.r + 2) * ss)) := by
  obtain ⟨hA, hr0, hrW, hss, hend⟩ := strFacts h hs
  have := stepLe (W := s.W) (j := 4 * s.r + 2) (by omega) hss
  exact strAddr (eK h (nK := N.n78) rfl (by norm_num) (by norm_num)) (e61 hs) (e59 h hs) rfl rfl rfl
    (by omega) (by have := h.toPreT.W2; omega) hss (by have := hs.ss1; omega) hA (by omega)
theorem e98 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n98.eval (envIS s a sa ss) = some (Sh.AS s a sa + 4 * ((4 * s.r + 3) * ss)) := by
  obtain ⟨hA, hr0, hrW, hss, hend⟩ := strFacts h hs
  have := stepLe (W := s.W) (j := 4 * s.r + 3) (by omega) hss
  exact strAddr (eK h (nK := N.n84) rfl (by norm_num) (by norm_num)) (e61 hs) (e59 h hs) rfl rfl rfl
    (by omega) (by have := h.toPreT.W2; omega) hss (by have := hs.ss1; omega) hA (by omega)

end Sol.F32S
