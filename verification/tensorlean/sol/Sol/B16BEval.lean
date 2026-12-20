import Sol.B16BNodes
import Sol.AddSymEval

/-! # Address facts for the 16-bit kernel whose second input is broadcast along the row

The kernel's addresses for its first input and its output are the two-input kernel's
(`AddSymEval.lean`). Under `dupA s`, the shape with the first input in the second input's place, each
such term evaluates exactly like the two-input kernel's term for the same quantity (`rfl`), so the
two-input lemmas carry over with the first input's preconditions alone. The broadcast input's one
address per row, `b + 2 q sb`, gets its own lemma, which needs no alignment. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.B16B
open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B PreT PreW envI qW)
open IntEval

/-- The shape with the first input also in the second input's place. -/
def dupA (s : Sh) : Sh := ⟨s.cx, s.tid, s.a, s.a, s.o, s.n, s.W, s.T, s.sa, s.sa, s.so⟩

theorem preT_dupA {s : Sh} (h : PreT s) : PreT (dupA s) := ⟨h.tid0, h.tid1, h.cx0, h.t1, h.T0, h.T1, h.W1, h.W2⟩

/-! Each first-input or output term evaluates like the two-input kernel's term for the same quantity. -/
theorem t0 (s : Sh) : N.n0.eval (envI s) = AddSym.N.n0.eval (envI (dupA s)) := rfl
theorem t1 (s : Sh) : N.n1.eval (envI s) = AddSym.N.n1.eval (envI (dupA s)) := rfl
theorem t2 (s : Sh) : N.n2.eval (envI s) = AddSym.N.n2.eval (envI (dupA s)) := rfl
theorem t3 (s : Sh) : N.n3.eval (envI s) = AddSym.N.n3.eval (envI (dupA s)) := rfl
theorem t4 (s : Sh) : N.n4.eval (envI s) = AddSym.N.n4.eval (envI (dupA s)) := rfl
theorem t5 (s : Sh) : N.n5.eval (envI s) = AddSym.N.n5.eval (envI (dupA s)) := rfl
theorem t6 (s : Sh) : N.n6.eval (envI s) = AddSym.N.n6.eval (envI (dupA s)) := rfl
theorem t7 (s : Sh) : N.n7.eval (envI s) = AddSym.N.n7.eval (envI (dupA s)) := rfl
theorem t8 (s : Sh) : N.n8.eval (envI s) = AddSym.N.n8.eval (envI (dupA s)) := rfl
theorem t9 (s : Sh) : N.n9.eval (envI s) = AddSym.N.n9.eval (envI (dupA s)) := rfl
theorem t10 (s : Sh) : N.n10.eval (envI s) = AddSym.N.n10.eval (envI (dupA s)) := rfl
theorem t11 (s : Sh) : N.n11.eval (envI s) = AddSym.N.n11.eval (envI (dupA s)) := rfl
theorem t12 (s : Sh) : N.n12.eval (envI s) = AddSym.N.n12.eval (envI (dupA s)) := rfl
theorem t13 (s : Sh) : N.n13.eval (envI s) = AddSym.N.n13.eval (envI (dupA s)) := rfl
theorem t14 (s : Sh) : N.n14.eval (envI s) = AddSym.N.n14.eval (envI (dupA s)) := rfl
theorem t15 (s : Sh) : N.n15.eval (envI s) = AddSym.N.n15.eval (envI (dupA s)) := rfl
theorem t16 (s : Sh) : N.n16.eval (envI s) = AddSym.N.n16.eval (envI (dupA s)) := rfl
theorem t17 (s : Sh) : N.n17.eval (envI s) = AddSym.N.n17.eval (envI (dupA s)) := rfl
theorem t18 (s : Sh) : N.n18.eval (envI s) = AddSym.N.n18.eval (envI (dupA s)) := rfl
theorem t19 (s : Sh) : N.n19.eval (envI s) = AddSym.N.n19.eval (envI (dupA s)) := rfl
theorem t20 (s : Sh) : N.n20.eval (envI s) = AddSym.N.n20.eval (envI (dupA s)) := rfl
theorem t21 (s : Sh) : N.n21.eval (envI s) = AddSym.N.n21.eval (envI (dupA s)) := rfl
theorem t22 (s : Sh) : N.n22.eval (envI s) = AddSym.N.n22.eval (envI (dupA s)) := rfl
theorem t23 (s : Sh) : N.n23.eval (envI s) = AddSym.N.n23.eval (envI (dupA s)) := rfl
theorem t24 (s : Sh) : N.n24.eval (envI s) = AddSym.N.n24.eval (envI (dupA s)) := rfl
theorem t25 (s : Sh) : N.n25.eval (envI s) = AddSym.N.n25.eval (envI (dupA s)) := rfl
theorem t26 (s : Sh) : N.n26.eval (envI s) = AddSym.N.n26.eval (envI (dupA s)) := rfl
theorem t27 (s : Sh) : N.n27.eval (envI s) = AddSym.N.n27.eval (envI (dupA s)) := rfl
theorem t28 (s : Sh) : N.n28.eval (envI s) = AddSym.N.n28.eval (envI (dupA s)) := rfl
theorem t29 (s : Sh) : N.n29.eval (envI s) = AddSym.N.n29.eval (envI (dupA s)) := rfl
theorem t30 (s : Sh) : N.n30.eval (envI s) = AddSym.N.n30.eval (envI (dupA s)) := rfl
theorem t31 (s : Sh) : N.n31.eval (envI s) = AddSym.N.n31.eval (envI (dupA s)) := rfl
theorem t32 (s : Sh) : N.n32.eval (envI s) = AddSym.N.n32.eval (envI (dupA s)) := rfl
theorem t33 (s : Sh) : N.n33.eval (envI s) = AddSym.N.n33.eval (envI (dupA s)) := rfl
theorem t34 (s : Sh) : N.n34.eval (envI s) = AddSym.N.n34.eval (envI (dupA s)) := rfl
theorem t35 (s : Sh) : N.n35.eval (envI s) = AddSym.N.n35.eval (envI (dupA s)) := rfl
theorem t36 (s : Sh) : N.n36.eval (envI s) = AddSym.N.n36.eval (envI (dupA s)) := rfl
theorem t37 (s : Sh) : N.n37.eval (envI s) = AddSym.N.n37.eval (envI (dupA s)) := rfl
theorem t38 (s : Sh) : N.n38.eval (envI s) = AddSym.N.n38.eval (envI (dupA s)) := rfl
theorem t39 (s : Sh) : N.n39.eval (envI s) = AddSym.N.n39.eval (envI (dupA s)) := rfl
theorem t40 (s : Sh) : N.n40.eval (envI s) = AddSym.N.n40.eval (envI (dupA s)) := rfl
theorem t41 (s : Sh) : N.n41.eval (envI s) = AddSym.N.n41.eval (envI (dupA s)) := rfl
theorem t42 (s : Sh) : N.n42.eval (envI s) = AddSym.N.n42.eval (envI (dupA s)) := rfl
theorem t43 (s : Sh) : N.n43.eval (envI s) = AddSym.N.n43.eval (envI (dupA s)) := rfl
theorem t44 (s : Sh) : N.n44.eval (envI s) = AddSym.N.n44.eval (envI (dupA s)) := rfl
theorem t45 (s : Sh) : N.n45.eval (envI s) = AddSym.N.n45.eval (envI (dupA s)) := rfl
theorem t46 (s : Sh) : N.n46.eval (envI s) = AddSym.N.n46.eval (envI (dupA s)) := rfl
theorem t47 (s : Sh) : N.n47.eval (envI s) = AddSym.N.n47.eval (envI (dupA s)) := rfl
theorem t48 (s : Sh) : N.n48.eval (envI s) = AddSym.N.n48.eval (envI (dupA s)) := rfl
theorem t49 (s : Sh) : N.n49.eval (envI s) = AddSym.N.n49.eval (envI (dupA s)) := rfl
theorem t50 (s : Sh) : N.n50.eval (envI s) = AddSym.N.n50.eval (envI (dupA s)) := rfl
theorem t51 (s : Sh) : N.n51.eval (envI s) = AddSym.N.n51.eval (envI (dupA s)) := rfl
theorem t52 (s : Sh) : N.n52.eval (envI s) = AddSym.N.n52.eval (envI (dupA s)) := rfl
theorem t53 (s : Sh) : N.n53.eval (envI s) = AddSym.N.n53.eval (envI (dupA s)) := rfl
theorem t54 (s : Sh) : N.n54.eval (envI s) = AddSym.N.n54.eval (envI (dupA s)) := rfl
theorem t55 (s : Sh) : N.n55.eval (envI s) = AddSym.N.n55.eval (envI (dupA s)) := rfl
theorem t56 (s : Sh) : N.n56.eval (envI s) = AddSym.N.n56.eval (envI (dupA s)) := rfl
theorem t57 (s : Sh) : N.n57.eval (envI s) = AddSym.N.n57.eval (envI (dupA s)) := rfl
theorem t58 (s : Sh) : N.n58.eval (envI s) = AddSym.N.n66.eval (envI (dupA s)) := rfl
theorem t59 (s : Sh) : N.n59.eval (envI s) = AddSym.N.n67.eval (envI (dupA s)) := rfl
theorem t60 (s : Sh) : N.n60.eval (envI s) = AddSym.N.n68.eval (envI (dupA s)) := rfl
theorem t61 (s : Sh) : N.n61.eval (envI s) = AddSym.N.n69.eval (envI (dupA s)) := rfl
theorem t62 (s : Sh) : N.n62.eval (envI s) = AddSym.N.n70.eval (envI (dupA s)) := rfl
theorem t63 (s : Sh) : N.n63.eval (envI s) = AddSym.N.n71.eval (envI (dupA s)) := rfl
theorem t64 (s : Sh) : N.n64.eval (envI s) = AddSym.N.n72.eval (envI (dupA s)) := rfl
theorem t65 (s : Sh) : N.n65.eval (envI s) = AddSym.N.n73.eval (envI (dupA s)) := rfl
theorem t66 (s : Sh) : N.n66.eval (envI s) = AddSym.N.n74.eval (envI (dupA s)) := rfl
theorem t67 (s : Sh) : N.n67.eval (envI s) = AddSym.N.n75.eval (envI (dupA s)) := rfl
theorem t68 (s : Sh) : N.n68.eval (envI s) = AddSym.N.n76.eval (envI (dupA s)) := rfl
theorem t69 (s : Sh) : N.n69.eval (envI s) = AddSym.N.n77.eval (envI (dupA s)) := rfl
theorem t75 (s : Sh) : N.n75.eval (envI s) = AddSym.N.n81.eval (envI (dupA s)) := rfl
theorem t76 (s : Sh) : N.n76.eval (envI s) = AddSym.N.n82.eval (envI (dupA s)) := rfl
theorem t77 (s : Sh) : N.n77.eval (envI s) = AddSym.N.n83.eval (envI (dupA s)) := rfl
theorem t78 (s : Sh) : N.n78.eval (envI s) = AddSym.N.n84.eval (envI (dupA s)) := rfl
theorem t79 (s : Sh) : N.n79.eval (envI s) = AddSym.N.n85.eval (envI (dupA s)) := rfl
theorem t80 (s : Sh) : N.n80.eval (envI s) = AddSym.N.n86.eval (envI (dupA s)) := rfl
theorem t81 (s : Sh) : N.n81.eval (envI s) = AddSym.N.n87.eval (envI (dupA s)) := rfl
theorem t82 (s : Sh) : N.n82.eval (envI s) = AddSym.N.n88.eval (envI (dupA s)) := rfl
theorem t83 (s : Sh) : N.n83.eval (envI s) = AddSym.N.n89.eval (envI (dupA s)) := rfl
theorem t84 (s : Sh) : N.n84.eval (envI s) = AddSym.N.n90.eval (envI (dupA s)) := rfl
theorem t85 (s : Sh) : N.n85.eval (envI s) = AddSym.N.n91.eval (envI (dupA s)) := rfl
theorem t86 (s : Sh) : N.n86.eval (envI s) = AddSym.N.n92.eval (envI (dupA s)) := rfl
theorem t87 (s : Sh) : N.n87.eval (envI s) = AddSym.N.n93.eval (envI (dupA s)) := rfl
theorem t88 (s : Sh) : N.n88.eval (envI s) = AddSym.N.n94.eval (envI (dupA s)) := rfl
theorem t89 (s : Sh) : N.n89.eval (envI s) = AddSym.N.n95.eval (envI (dupA s)) := rfl
theorem t90 (s : Sh) : N.n90.eval (envI s) = AddSym.N.n96.eval (envI (dupA s)) := rfl
theorem t91 (s : Sh) : N.n91.eval (envI s) = AddSym.N.n97.eval (envI (dupA s)) := rfl
theorem t92 (s : Sh) : N.n92.eval (envI s) = AddSym.N.n98.eval (envI (dupA s)) := rfl
theorem t93 (s : Sh) : N.n93.eval (envI s) = AddSym.N.n99.eval (envI (dupA s)) := rfl
theorem t94 (s : Sh) : N.n94.eval (envI s) = AddSym.N.n100.eval (envI (dupA s)) := rfl
theorem t95 (s : Sh) : N.n95.eval (envI s) = AddSym.N.n101.eval (envI (dupA s)) := rfl
theorem t96 (s : Sh) : N.n96.eval (envI s) = AddSym.N.n102.eval (envI (dupA s)) := rfl
theorem t97 (s : Sh) : N.n97.eval (envI s) = AddSym.N.n103.eval (envI (dupA s)) := rfl
theorem t98 (s : Sh) : N.n98.eval (envI s) = AddSym.N.n104.eval (envI (dupA s)) := rfl
theorem t99 (s : Sh) : N.n99.eval (envI s) = AddSym.N.n105.eval (envI (dupA s)) := rfl
theorem t100 (s : Sh) : N.n100.eval (envI s) = AddSym.N.n106.eval (envI (dupA s)) := rfl
theorem t101 (s : Sh) : N.n101.eval (envI s) = AddSym.N.n107.eval (envI (dupA s)) := rfl
theorem t102 (s : Sh) : N.n102.eval (envI s) = AddSym.N.n108.eval (envI (dupA s)) := rfl
theorem t103 (s : Sh) : N.n103.eval (envI s) = AddSym.N.n109.eval (envI (dupA s)) := rfl
theorem t104 (s : Sh) : N.n104.eval (envI s) = AddSym.N.n110.eval (envI (dupA s)) := rfl
theorem t105 (s : Sh) : N.n105.eval (envI s) = AddSym.N.n111.eval (envI (dupA s)) := rfl
theorem t106 (s : Sh) : N.n106.eval (envI s) = AddSym.N.n112.eval (envI (dupA s)) := rfl
theorem t107 (s : Sh) : N.n107.eval (envI s) = AddSym.N.n113.eval (envI (dupA s)) := rfl
theorem t108 (s : Sh) : N.n108.eval (envI s) = AddSym.N.n114.eval (envI (dupA s)) := rfl
theorem t109 (s : Sh) : N.n109.eval (envI s) = AddSym.N.n115.eval (envI (dupA s)) := rfl
theorem t110 (s : Sh) : N.n110.eval (envI s) = AddSym.N.n116.eval (envI (dupA s)) := rfl
theorem t111 (s : Sh) : N.n111.eval (envI s) = AddSym.N.n117.eval (envI (dupA s)) := rfl
theorem t112 (s : Sh) : N.n112.eval (envI s) = AddSym.N.n118.eval (envI (dupA s)) := rfl
theorem t113 (s : Sh) : N.n113.eval (envI s) = AddSym.N.n119.eval (envI (dupA s)) := rfl
theorem t114 (s : Sh) : N.n114.eval (envI s) = AddSym.N.n120.eval (envI (dupA s)) := rfl
theorem t115 (s : Sh) : N.n115.eval (envI s) = AddSym.N.n121.eval (envI (dupA s)) := rfl
theorem t116 (s : Sh) : N.n116.eval (envI s) = AddSym.N.n122.eval (envI (dupA s)) := rfl
theorem t117 (s : Sh) : N.n117.eval (envI s) = AddSym.N.n124.eval (envI (dupA s)) := rfl
theorem t118 (s : Sh) : N.n118.eval (envI s) = AddSym.N.n125.eval (envI (dupA s)) := rfl
theorem t119 (s : Sh) : N.n119.eval (envI s) = AddSym.N.n126.eval (envI (dupA s)) := rfl
theorem t120 (s : Sh) : N.n120.eval (envI s) = AddSym.N.n128.eval (envI (dupA s)) := rfl
theorem t121 (s : Sh) : N.n121.eval (envI s) = AddSym.N.n129.eval (envI (dupA s)) := rfl
theorem t122 (s : Sh) : N.n122.eval (envI s) = AddSym.N.n130.eval (envI (dupA s)) := rfl
theorem t123 (s : Sh) : N.n123.eval (envI s) = AddSym.N.n131.eval (envI (dupA s)) := rfl
theorem t124 (s : Sh) : N.n124.eval (envI s) = AddSym.N.n133.eval (envI (dupA s)) := rfl

/-! The two-input kernel's evaluation lemmas, carried over. -/
theorem e2 {s : Sh} (h : PreT s) : N.n2.eval (envI s) = some (256 * s.cx) :=
  (t2 s).trans (AddSym.e2 (preT_dupA h))
theorem e4 {s : Sh} (h : PreT s) : N.n4.eval (envI s) = some s.t :=
  (t4 s).trans (AddSym.e4 (preT_dupA h))
theorem e6 {s : Sh} (h : PreT s) : N.n6.eval (envI s) = some (if s.T ≤ s.t then 1 else 0) :=
  (t6 s).trans (AddSym.e6 (preT_dupA h))
theorem e9 {s : Sh} (h : PreT s) : N.n9.eval (envI s) = some s.W :=
  (t9 s).trans (AddSym.e9 (preT_dupA h))
theorem e11 {s : Sh} (h : PreT s) : N.n11.eval (envI s) = some s.W :=
  (t11 s).trans (AddSym.e11 (preT_dupA h))
theorem e12 {s : Sh} (h : PreT s) : N.n12.eval (envI s) = some s.q :=
  (t12 s).trans (AddSym.e12 (preT_dupA h))
theorem e13 {s : Sh} (h : PreT s) : N.n13.eval (envI s) = some (s.q * s.W) :=
  (t13 s).trans (AddSym.e13 (preT_dupA h))
theorem e14 {s : Sh} (h : PreT s) : N.n14.eval (envI s) = some s.r :=
  (t14 s).trans (AddSym.e14 (preT_dupA h))
theorem e16 {s : Sh} (h : PreT s) : N.n16.eval (envI s) = some (8 * s.r) :=
  (t16 s).trans (AddSym.e16 (preT_dupA h))
theorem e17 {s : Sh} (h : PreT s) : N.n17.eval (envI s) = some (8 * s.r) :=
  (t17 s).trans (AddSym.e17 (preT_dupA h))
theorem e21 {s : Sh} (h : PreT s) : N.n21.eval (envI s) = some 0 :=
  (t21 s).trans (AddSym.e21 (preT_dupA h))
theorem e23 {s : Sh} (h : PreT s) : N.n23.eval (envI s) = some 0 :=
  (t23 s).trans (AddSym.e23 (preT_dupA h))
theorem e25 {s : Sh} (h : PreT s) : N.n25.eval (envI s) = some 0 :=
  (t25 s).trans (AddSym.e25 (preT_dupA h))
theorem e26 {s : Sh} (h : PreT s) : N.n26.eval (envI s) = some s.q :=
  (t26 s).trans (AddSym.e26 (preT_dupA h))
theorem e31 {s : Sh} (h : PreW (dupA s)) : N.n31.eval (envI s) = some s.P :=
  (t31 s).trans (AddSym.e31 h)
theorem e52 {s : Sh} (h : PreW (dupA s)) : N.n52.eval (envI s) = some s.A :=
  (t52 s).trans (AddSym.e52 h)
theorem e32 {s : Sh} (h : PreW (dupA s)) : N.n32.eval (envI s) = some (s.P / 2) :=
  (t32 s).trans (AddSym.e32 h)
theorem e34 {s : Sh} (h : PreW (dupA s)) : N.n34.eval (envI s) = some 0 :=
  (t34 s).trans (AddSym.e34 h)
theorem e36 {s : Sh} (h : PreW (dupA s)) : N.n36.eval (envI s) = some 0 :=
  (t36 s).trans (AddSym.e36 h)
theorem e37 {s : Sh} (h : PreW (dupA s)) : N.n37.eval (envI s) = some (s.P / 2) :=
  (t37 s).trans (AddSym.e37 h)
theorem e39 {s : Sh} (h : PreW (dupA s)) : N.n39.eval (envI s) = some (s.P / 2) :=
  (t39 s).trans (AddSym.e39 h)
theorem e40 {s : Sh} (h : PreW (dupA s)) : N.n40.eval (envI s) = some 0 :=
  (t40 s).trans (AddSym.e40 h)
theorem e41 {s : Sh} (h : PreW (dupA s)) : N.n41.eval (envI s) = some (8 * s.r) :=
  (t41 s).trans (AddSym.e41 h)
theorem e45 {s : Sh} (h : PreW (dupA s)) : N.n45.eval (envI s) = some s.n :=
  (t45 s).trans (AddSym.e45 h)
theorem e42 {s : Sh} (h : PreW (dupA s)) : N.n42.eval (envI s) = some 0 :=
  (t42 s).trans (AddSym.e42 h)
theorem e47 {s : Sh} (h : PreW (dupA s)) : N.n47.eval (envI s) = some (if s.n < 8 * s.r + 8 then 1 else 0) :=
  (t47 s).trans (AddSym.e47 h)
theorem e53 {s : Sh} (h : PreW (dupA s)) : N.n53.eval (envI s) = some (16 * s.r) :=
  (t53 s).trans (AddSym.e53 h)
theorem e54 {s : Sh} (h : PreW (dupA s)) : N.n54.eval (envI s) = some (s.A + 16 * s.r) :=
  (t54 s).trans (AddSym.e54 h)
theorem e58 {s : Sh} (h : PreW (dupA s)) : N.n58.eval (envI s) = some (s.P + 16 * s.r) :=
  (t58 s).trans (AddSym.e66 h)
theorem e57 {s : Sh} (h : PreW (dupA s)) : N.n57.eval (envI s) = some 0 :=
  (t57 s).trans (AddSym.e57 h)
theorem e61 {s : Sh} (h : PreW (dupA s)) : N.n61.eval (envI s) = some (s.P + 16 * s.r) :=
  (t61 s).trans (AddSym.e69 h)
theorem e76 {s : Sh} (h : PreW (dupA s)) : N.n76.eval (envI s) = some (if s.n ≤ 8 * s.r then 1 else 0) :=
  (t76 s).trans (AddSym.e82 h)
theorem e81 {s : Sh} (h : PreW (dupA s)) : N.n81.eval (envI s) = some (if s.n ≤ 8 * s.r + 1 then 1 else 0) :=
  (t81 s).trans (AddSym.e87 h)
theorem e86 {s : Sh} (h : PreW (dupA s)) : N.n86.eval (envI s) = some (if s.n ≤ 8 * s.r + 2 then 1 else 0) :=
  (t86 s).trans (AddSym.e92 h)
theorem e91 {s : Sh} (h : PreW (dupA s)) : N.n91.eval (envI s) = some (if s.n ≤ 8 * s.r + 3 then 1 else 0) :=
  (t91 s).trans (AddSym.e97 h)
theorem e96 {s : Sh} (h : PreW (dupA s)) : N.n96.eval (envI s) = some (if s.n ≤ 8 * s.r + 4 then 1 else 0) :=
  (t96 s).trans (AddSym.e102 h)
theorem e102 {s : Sh} (h : PreW (dupA s)) : N.n102.eval (envI s) = some (if s.n ≤ 8 * s.r + 5 then 1 else 0) :=
  (t102 s).trans (AddSym.e108 h)
theorem e108 {s : Sh} (h : PreW (dupA s)) : N.n108.eval (envI s) = some (if s.n ≤ 8 * s.r + 6 then 1 else 0) :=
  (t108 s).trans (AddSym.e114 h)
theorem e114 {s : Sh} (h : PreW (dupA s)) : N.n114.eval (envI s) = some (if s.n ≤ 8 * s.r + 7 then 1 else 0) :=
  (t114 s).trans (AddSym.e120 h)
theorem e63 {s : Sh} (h : PreW (dupA s)) : N.n63.eval (envI s) = some ((s.P + 16 * s.r) + 4) :=
  (t63 s).trans (AddSym.e71 h)
theorem e64 {s : Sh} (h : PreW (dupA s)) : N.n64.eval (envI s) = some ((s.P + 16 * s.r) + 8) :=
  (t64 s).trans (AddSym.e72 h)
theorem e66 {s : Sh} (h : PreW (dupA s)) : N.n66.eval (envI s) = some ((s.P + 16 * s.r) + 12) :=
  (t66 s).trans (AddSym.e74 h)
theorem e67 {s : Sh} (h : PreW (dupA s)) : N.n67.eval (envI s) = some ((s.A + 16 * s.r) + 4) :=
  (t67 s).trans (AddSym.e75 h)
theorem e68 {s : Sh} (h : PreW (dupA s)) : N.n68.eval (envI s) = some ((s.A + 16 * s.r) + 8) :=
  (t68 s).trans (AddSym.e76 h)
theorem e69 {s : Sh} (h : PreW (dupA s)) : N.n69.eval (envI s) = some ((s.A + 16 * s.r) + 12) :=
  (t69 s).trans (AddSym.e77 h)
theorem e116 {s : Sh} (h : PreW (dupA s)) : N.n116.eval (envI s) = some ((s.A + 16 * s.r) + 2) :=
  (t116 s).trans (AddSym.e122 h)
theorem e119 {s : Sh} (h : PreW (dupA s)) : N.n119.eval (envI s) = some ((s.A + 16 * s.r) + 6) :=
  (t119 s).trans (AddSym.e126 h)
theorem e123 {s : Sh} (h : PreW (dupA s)) : N.n123.eval (envI s) = some ((s.A + 16 * s.r) + 10) :=
  (t123 s).trans (AddSym.e131 h)
theorem e115 {s : Sh} (h : PreW (dupA s)) : N.n115.eval (envI s) = some ((s.P + 16 * s.r) + 2) :=
  (t115 s).trans (AddSym.e121 h)
theorem e117 {s : Sh} (h : PreW (dupA s)) : N.n117.eval (envI s) = some ((s.P + 16 * s.r) + 4) :=
  (t117 s).trans (AddSym.e124 h)
theorem e118 {s : Sh} (h : PreW (dupA s)) : N.n118.eval (envI s) = some ((s.P + 16 * s.r) + 6) :=
  (t118 s).trans (AddSym.e125 h)
theorem e120 {s : Sh} (h : PreW (dupA s)) : N.n120.eval (envI s) = some ((s.P + 16 * s.r) + 8) :=
  (t120 s).trans (AddSym.e128 h)
theorem e122 {s : Sh} (h : PreW (dupA s)) : N.n122.eval (envI s) = some ((s.P + 16 * s.r) + 10) :=
  (t122 s).trans (AddSym.e130 h)
theorem e124 {s : Sh} (h : PreW (dupA s)) : N.n124.eval (envI s) = some ((s.P + 16 * s.r) + 12) :=
  (t124 s).trans (AddSym.e133 h)

/-- The broadcast input's address for the thread's row: `b + 2 (q sb)`. -/
def bS (s : Sh) : ℤ := s.b + 2 * (s.q * s.sb)

theorem e74 {s : Sh} (h : PreT s) (hs0 : 0 ≤ s.sb) (hs1 : s.sb < 2 ^ 31) (hq : s.q * s.sb < 2 ^ 31)
    (hb0 : 0 ≤ s.b) (hend : s.b + 2 * (s.q * s.sb) + 16 * s.W + 64 < 2 ^ 62) :
    N.n74.eval (envI s) = some (bS s) := by
  have := h.W1; have := h.W2; have hqq := qW h; have := h.t1
  have hqs : 0 ≤ s.q * s.sb := Int.mul_nonneg hqq.1 hs0
  have e26' : N.n26.eval (envI s) = some s.q := (t26 s).trans (AddSym.e26 (preT_dupA h))
  have hMe : N.n72.eval (envI s) = some (s.q * s.sb) := by
    rw [show N.n72 = .app2 (.ibin .mulLo ⟨.s, .w32⟩) N.n26 (.var (.param 44 .w32)) from rfl,
      eval_app2 e26' (eval_var _), ev_mulLo (by bnd) (by bnd) (by bnd)]
  have hWe : N.n73.eval (envI s) = some (s.q * s.sb * 2) := by
    rw [show N.n73 = .app2 (.mulWide ⟨.s, .w32⟩) N.n72 (.const 2) from rfl, eval_app2 hMe (eval_const _),
      ev_mulWide32 rfl (by bnd) (by bnd) (by bnd)]
  rw [show N.n74 = .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 8 .w64)) N.n73 from rfl,
    eval_app2 (eval_var _) hWe, ev_add (by bnd) (by bnd) (by bnd)]
  unfold bS; congr 1; ring

end Sol.B16B
