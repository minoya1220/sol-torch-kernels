import Sol.F32BNodes
import Sol.F32Eval

/-! # Address facts for the fp32 kernel whose second input is broadcast along the row

The kernel's addresses for its first input and its output are the two-input kernel's, at the same
parameter offsets. Under `s.dupA`, the shape with the first input in the second input's place, each
such term evaluates exactly like the two-input kernel's term for the same quantity (`rfl`), so the
two-input lemmas carry over; their preconditions then hold for the first input alone. The broadcast
input's one address per row, `B = b + 4 q sb`, gets its own lemma, which needs no alignment. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.F32B
open Sol.F32 IntEval

/-- The shape with the first input also in the second input's place. -/
def dupA (s : Sh) : Sh := ⟨s.cx, s.tid, s.a, s.a, s.o, s.n, s.W, s.T, s.sa, s.sa, s.so⟩

theorem preT_dupA {s : Sh} (h : PreT s) : PreT (dupA s) := ⟨h.tid0, h.tid1, h.cx0, h.t1, h.T0, h.T1, h.W1, h.W2⟩

/-! Each first-input or output term evaluates like the two-input kernel's term for the same quantity. -/
theorem t0 (s : Sh) : N.n0.eval (envI s) = F32.N.n0.eval (envI (dupA s)) := rfl
theorem t1 (s : Sh) : N.n1.eval (envI s) = F32.N.n1.eval (envI (dupA s)) := rfl
theorem t2 (s : Sh) : N.n2.eval (envI s) = F32.N.n2.eval (envI (dupA s)) := rfl
theorem t3 (s : Sh) : N.n3.eval (envI s) = F32.N.n3.eval (envI (dupA s)) := rfl
theorem t4 (s : Sh) : N.n4.eval (envI s) = F32.N.n4.eval (envI (dupA s)) := rfl
theorem t5 (s : Sh) : N.n5.eval (envI s) = F32.N.n5.eval (envI (dupA s)) := rfl
theorem t6 (s : Sh) : N.n6.eval (envI s) = F32.N.n6.eval (envI (dupA s)) := rfl
theorem t7 (s : Sh) : N.n7.eval (envI s) = F32.N.n7.eval (envI (dupA s)) := rfl
theorem t8 (s : Sh) : N.n8.eval (envI s) = F32.N.n8.eval (envI (dupA s)) := rfl
theorem t9 (s : Sh) : N.n9.eval (envI s) = F32.N.n9.eval (envI (dupA s)) := rfl
theorem t10 (s : Sh) : N.n10.eval (envI s) = F32.N.n10.eval (envI (dupA s)) := rfl
theorem t11 (s : Sh) : N.n11.eval (envI s) = F32.N.n11.eval (envI (dupA s)) := rfl
theorem t12 (s : Sh) : N.n12.eval (envI s) = F32.N.n12.eval (envI (dupA s)) := rfl
theorem t13 (s : Sh) : N.n13.eval (envI s) = F32.N.n13.eval (envI (dupA s)) := rfl
theorem t14 (s : Sh) : N.n14.eval (envI s) = F32.N.n14.eval (envI (dupA s)) := rfl
theorem t15 (s : Sh) : N.n15.eval (envI s) = F32.N.n15.eval (envI (dupA s)) := rfl
theorem t16 (s : Sh) : N.n16.eval (envI s) = F32.N.n16.eval (envI (dupA s)) := rfl
theorem t17 (s : Sh) : N.n17.eval (envI s) = F32.N.n17.eval (envI (dupA s)) := rfl
theorem t18 (s : Sh) : N.n18.eval (envI s) = F32.N.n18.eval (envI (dupA s)) := rfl
theorem t19 (s : Sh) : N.n19.eval (envI s) = F32.N.n19.eval (envI (dupA s)) := rfl
theorem t20 (s : Sh) : N.n20.eval (envI s) = F32.N.n20.eval (envI (dupA s)) := rfl
theorem t21 (s : Sh) : N.n21.eval (envI s) = F32.N.n21.eval (envI (dupA s)) := rfl
theorem t22 (s : Sh) : N.n22.eval (envI s) = F32.N.n22.eval (envI (dupA s)) := rfl
theorem t23 (s : Sh) : N.n23.eval (envI s) = F32.N.n23.eval (envI (dupA s)) := rfl
theorem t24 (s : Sh) : N.n24.eval (envI s) = F32.N.n24.eval (envI (dupA s)) := rfl
theorem t25 (s : Sh) : N.n25.eval (envI s) = F32.N.n25.eval (envI (dupA s)) := rfl
theorem t26 (s : Sh) : N.n26.eval (envI s) = F32.N.n26.eval (envI (dupA s)) := rfl
theorem t27 (s : Sh) : N.n27.eval (envI s) = F32.N.n27.eval (envI (dupA s)) := rfl
theorem t28 (s : Sh) : N.n28.eval (envI s) = F32.N.n28.eval (envI (dupA s)) := rfl
theorem t29 (s : Sh) : N.n29.eval (envI s) = F32.N.n29.eval (envI (dupA s)) := rfl
theorem t30 (s : Sh) : N.n30.eval (envI s) = F32.N.n30.eval (envI (dupA s)) := rfl
theorem t31 (s : Sh) : N.n31.eval (envI s) = F32.N.n31.eval (envI (dupA s)) := rfl
theorem t32 (s : Sh) : N.n32.eval (envI s) = F32.N.n32.eval (envI (dupA s)) := rfl
theorem t33 (s : Sh) : N.n33.eval (envI s) = F32.N.n33.eval (envI (dupA s)) := rfl
theorem t34 (s : Sh) : N.n34.eval (envI s) = F32.N.n34.eval (envI (dupA s)) := rfl
theorem t35 (s : Sh) : N.n35.eval (envI s) = F32.N.n35.eval (envI (dupA s)) := rfl
theorem t36 (s : Sh) : N.n36.eval (envI s) = F32.N.n36.eval (envI (dupA s)) := rfl
theorem t37 (s : Sh) : N.n37.eval (envI s) = F32.N.n37.eval (envI (dupA s)) := rfl
theorem t38 (s : Sh) : N.n38.eval (envI s) = F32.N.n38.eval (envI (dupA s)) := rfl
theorem t39 (s : Sh) : N.n39.eval (envI s) = F32.N.n39.eval (envI (dupA s)) := rfl
theorem t40 (s : Sh) : N.n40.eval (envI s) = F32.N.n40.eval (envI (dupA s)) := rfl
theorem t41 (s : Sh) : N.n41.eval (envI s) = F32.N.n41.eval (envI (dupA s)) := rfl
theorem t42 (s : Sh) : N.n42.eval (envI s) = F32.N.n42.eval (envI (dupA s)) := rfl
theorem t43 (s : Sh) : N.n43.eval (envI s) = F32.N.n43.eval (envI (dupA s)) := rfl
theorem t44 (s : Sh) : N.n44.eval (envI s) = F32.N.n44.eval (envI (dupA s)) := rfl
theorem t45 (s : Sh) : N.n45.eval (envI s) = F32.N.n45.eval (envI (dupA s)) := rfl
theorem t46 (s : Sh) : N.n46.eval (envI s) = F32.N.n46.eval (envI (dupA s)) := rfl
theorem t47 (s : Sh) : N.n47.eval (envI s) = F32.N.n47.eval (envI (dupA s)) := rfl
theorem t48 (s : Sh) : N.n48.eval (envI s) = F32.N.n48.eval (envI (dupA s)) := rfl
theorem t49 (s : Sh) : N.n49.eval (envI s) = F32.N.n49.eval (envI (dupA s)) := rfl
theorem t50 (s : Sh) : N.n50.eval (envI s) = F32.N.n50.eval (envI (dupA s)) := rfl
theorem t51 (s : Sh) : N.n51.eval (envI s) = F32.N.n51.eval (envI (dupA s)) := rfl
theorem t52 (s : Sh) : N.n52.eval (envI s) = F32.N.n52.eval (envI (dupA s)) := rfl
theorem t53 (s : Sh) : N.n53.eval (envI s) = F32.N.n53.eval (envI (dupA s)) := rfl
theorem t54 (s : Sh) : N.n54.eval (envI s) = F32.N.n54.eval (envI (dupA s)) := rfl
theorem t55 (s : Sh) : N.n55.eval (envI s) = F32.N.n55.eval (envI (dupA s)) := rfl
theorem t56 (s : Sh) : N.n56.eval (envI s) = F32.N.n64.eval (envI (dupA s)) := rfl
theorem t57 (s : Sh) : N.n57.eval (envI s) = F32.N.n65.eval (envI (dupA s)) := rfl
theorem t58 (s : Sh) : N.n58.eval (envI s) = F32.N.n66.eval (envI (dupA s)) := rfl
theorem t59 (s : Sh) : N.n59.eval (envI s) = F32.N.n67.eval (envI (dupA s)) := rfl
theorem t60 (s : Sh) : N.n60.eval (envI s) = F32.N.n68.eval (envI (dupA s)) := rfl
theorem t61 (s : Sh) : N.n61.eval (envI s) = F32.N.n69.eval (envI (dupA s)) := rfl
theorem t62 (s : Sh) : N.n62.eval (envI s) = F32.N.n70.eval (envI (dupA s)) := rfl
theorem t63 (s : Sh) : N.n63.eval (envI s) = F32.N.n71.eval (envI (dupA s)) := rfl
theorem t69 (s : Sh) : N.n69.eval (envI s) = F32.N.n73.eval (envI (dupA s)) := rfl
theorem t70 (s : Sh) : N.n70.eval (envI s) = F32.N.n74.eval (envI (dupA s)) := rfl
theorem t71 (s : Sh) : N.n71.eval (envI s) = F32.N.n75.eval (envI (dupA s)) := rfl
theorem t72 (s : Sh) : N.n72.eval (envI s) = F32.N.n76.eval (envI (dupA s)) := rfl
theorem t73 (s : Sh) : N.n73.eval (envI s) = F32.N.n77.eval (envI (dupA s)) := rfl
theorem t74 (s : Sh) : N.n74.eval (envI s) = F32.N.n78.eval (envI (dupA s)) := rfl
theorem t75 (s : Sh) : N.n75.eval (envI s) = F32.N.n79.eval (envI (dupA s)) := rfl
theorem t76 (s : Sh) : N.n76.eval (envI s) = F32.N.n80.eval (envI (dupA s)) := rfl
theorem t77 (s : Sh) : N.n77.eval (envI s) = F32.N.n81.eval (envI (dupA s)) := rfl
theorem t78 (s : Sh) : N.n78.eval (envI s) = F32.N.n82.eval (envI (dupA s)) := rfl
theorem t79 (s : Sh) : N.n79.eval (envI s) = F32.N.n83.eval (envI (dupA s)) := rfl
theorem t80 (s : Sh) : N.n80.eval (envI s) = F32.N.n84.eval (envI (dupA s)) := rfl
theorem t81 (s : Sh) : N.n81.eval (envI s) = F32.N.n85.eval (envI (dupA s)) := rfl
theorem t82 (s : Sh) : N.n82.eval (envI s) = F32.N.n86.eval (envI (dupA s)) := rfl
theorem t83 (s : Sh) : N.n83.eval (envI s) = F32.N.n87.eval (envI (dupA s)) := rfl
theorem t84 (s : Sh) : N.n84.eval (envI s) = F32.N.n88.eval (envI (dupA s)) := rfl
theorem t85 (s : Sh) : N.n85.eval (envI s) = F32.N.n89.eval (envI (dupA s)) := rfl
theorem t86 (s : Sh) : N.n86.eval (envI s) = F32.N.n90.eval (envI (dupA s)) := rfl
theorem t87 (s : Sh) : N.n87.eval (envI s) = F32.N.n91.eval (envI (dupA s)) := rfl
theorem t88 (s : Sh) : N.n88.eval (envI s) = F32.N.n92.eval (envI (dupA s)) := rfl
theorem t89 (s : Sh) : N.n89.eval (envI s) = F32.N.n94.eval (envI (dupA s)) := rfl
theorem t90 (s : Sh) : N.n90.eval (envI s) = F32.N.n95.eval (envI (dupA s)) := rfl
theorem t91 (s : Sh) : N.n91.eval (envI s) = F32.N.n96.eval (envI (dupA s)) := rfl

/-! The two-input kernel's evaluation lemmas, carried over. -/
theorem e6 {s : Sh} (h : PreT s) : N.n6.eval (envI s) = some (if s.T ≤ s.t then 1 else 0) :=
  (t6 s).trans (F32.e6 (preT_dupA h))
theorem e45 {s : Sh} (h : PreW (dupA s)) : N.n45.eval (envI s) = some (if s.n < 4 * s.r + 4 then 1 else 0) :=
  (t45 s).trans (F32.e45 h)
theorem e52 {s : Sh} (h : PreW (dupA s)) : N.n52.eval (envI s) = some (s.A + 16 * s.r) :=
  (t52 s).trans (F32.e52 h)
theorem e55 {s : Sh} (h : PreW (dupA s)) : N.n55.eval (envI s) = some 0 :=
  (t55 s).trans (F32.e55 h)
theorem e56 {s : Sh} (h : PreW (dupA s)) : N.n56.eval (envI s) = some (s.P + 16 * s.r) :=
  (t56 s).trans (F32.e64 h)
theorem e59 {s : Sh} (h : PreW (dupA s)) : N.n59.eval (envI s) = some (s.P + 16 * s.r) :=
  (t59 s).trans (F32.e67 h)
theorem e60 {s : Sh} (h : PreW (dupA s)) : N.n60.eval (envI s) = some ((s.P + 16 * s.r) + 4) :=
  (t60 s).trans (F32.e68 h)
theorem e61 {s : Sh} (h : PreW (dupA s)) : N.n61.eval (envI s) = some ((s.P + 16 * s.r) + 8) :=
  (t61 s).trans (F32.e69 h)
theorem e62 {s : Sh} (h : PreW (dupA s)) : N.n62.eval (envI s) = some ((s.P + 16 * s.r) + 12) :=
  (t62 s).trans (F32.e70 h)
theorem e63 {s : Sh} (h : PreW (dupA s)) : N.n63.eval (envI s) = some ((s.A + 16 * s.r) + 8) :=
  (t63 s).trans (F32.e71 h)
theorem e70 {s : Sh} (h : PreW (dupA s)) : N.n70.eval (envI s) = some (if s.n ≤ 4 * s.r then 1 else 0) :=
  (t70 s).trans (F32.e74 h)
theorem e75 {s : Sh} (h : PreW (dupA s)) : N.n75.eval (envI s) = some (if s.n ≤ 4 * s.r + 1 then 1 else 0) :=
  (t75 s).trans (F32.e79 h)
theorem e80 {s : Sh} (h : PreW (dupA s)) : N.n80.eval (envI s) = some (if s.n ≤ 4 * s.r + 2 then 1 else 0) :=
  (t80 s).trans (F32.e84 h)
theorem e86 {s : Sh} (h : PreW (dupA s)) : N.n86.eval (envI s) = some (if s.n ≤ 4 * s.r + 3 then 1 else 0) :=
  (t86 s).trans (F32.e90 h)
theorem e87 {s : Sh} (h : PreW (dupA s)) : N.n87.eval (envI s) = some ((s.P + 16 * s.r) + 4) :=
  (t87 s).trans (F32.e91 h)
theorem e88 {s : Sh} (h : PreW (dupA s)) : N.n88.eval (envI s) = some ((s.A + 16 * s.r) + 4) :=
  (t88 s).trans (F32.e92 h)
theorem e89 {s : Sh} (h : PreW (dupA s)) : N.n89.eval (envI s) = some ((s.P + 16 * s.r) + 8) :=
  (t89 s).trans (F32.e94 h)
theorem e90 {s : Sh} (h : PreW (dupA s)) : N.n90.eval (envI s) = some ((s.P + 16 * s.r) + 12) :=
  (t90 s).trans (F32.e95 h)
theorem e91 {s : Sh} (h : PreW (dupA s)) : N.n91.eval (envI s) = some ((s.A + 16 * s.r) + 12) :=
  (t91 s).trans (F32.e96 h)

/-- The broadcast input's address for the thread's row: `b + 4 (q sb)`. -/
def bS (s : Sh) : ℤ := s.b + 4 * (s.q * s.sb)

theorem e68 {s : Sh} (h : PreT s) (hs0 : 0 ≤ s.sb) (hs1 : s.sb < 2 ^ 31) (hq : s.q * s.sb < 2 ^ 31)
    (hb0 : 0 ≤ s.b) (hend : s.b + 4 * (s.q * s.sb) + 16 * s.W + 64 < 2 ^ 62) :
    N.n68.eval (envI s) = some (bS s) := by
  have := h.W1; have := h.W2; have hqq := qW h; have := h.t1
  have hqs : 0 ≤ s.q * s.sb := Int.mul_nonneg hqq.1 hs0
  have e26' : N.n26.eval (envI s) = some s.q := (t26 s).trans (F32.e26 (preT_dupA h))
  have hMe : N.n66.eval (envI s) = some (s.q * s.sb) := by
    rw [show N.n66 = .app2 (.ibin .mulLo ⟨.s, .w32⟩) N.n26 (.var (.param 44 .w32)) from rfl,
      eval_app2 e26' (eval_var _), ev_mulLo (by bnd) (by bnd) (by bnd)]
  have hWe : N.n67.eval (envI s) = some (s.q * s.sb * 4) := by
    rw [show N.n67 = .app2 (.mulWide ⟨.s, .w32⟩) N.n66 (.const 4) from rfl, eval_app2 hMe (eval_const _),
      ev_mulWide32 rfl (by bnd) (by bnd) (by bnd)]
  rw [show N.n68 = .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 8 .w64)) N.n67 from rfl,
    eval_app2 (eval_var _) hWe, ev_add (by bnd) (by bnd) (by bnd)]
  unfold bS; congr 1; ring

end Sol.F32B
