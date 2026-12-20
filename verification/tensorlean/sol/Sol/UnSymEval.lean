import Sol.UnSymNodes
import Sol.AddSymEval

/-! # Address facts for the one-input kernel, from the add kernel's

The one-input kernel computes its addresses with the same instructions as the add kernel, on its own
parameter offsets. Each of its address and guard terms, valued at its offsets, evaluates exactly like
the add kernel's term for the same quantity (input `a` or output side), by unfolding (`rfl`), so the
add kernel's lemmas carry over. The node match was found by comparing terms with parameters named
by role; Lean checks each pairing. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.UnSym
open Sol.AddSym

/-- The one-input kernel's integer valuation: parameters at its own offsets. -/
def envIU (s : Sh) : Var → Option ℤ
  | .tid => some s.tid
  | .sreg .ctaidX => some s.cx
  | .param 0 .w64 => some s.a
  | .param 8 .w64 => some s.o
  | .param 16 .w32 => some s.n
  | .param 20 .w32 => some s.W
  | .param 24 .w32 => some s.T
  | .param 32 .w32 => some s.sa
  | .param 36 .w32 => some s.so
  | _ => none

/-! Each term evaluates like the add kernel's term for the same quantity. -/
theorem t0 (s : Sh) : N.n0.eval (envIU s) = AddSym.N.n0.eval (envI s) := rfl
theorem t1 (s : Sh) : N.n1.eval (envIU s) = AddSym.N.n1.eval (envI s) := rfl
theorem t2 (s : Sh) : N.n2.eval (envIU s) = AddSym.N.n2.eval (envI s) := rfl
theorem t3 (s : Sh) : N.n3.eval (envIU s) = AddSym.N.n3.eval (envI s) := rfl
theorem t4 (s : Sh) : N.n4.eval (envIU s) = AddSym.N.n4.eval (envI s) := rfl
theorem t5 (s : Sh) : N.n5.eval (envIU s) = AddSym.N.n5.eval (envI s) := rfl
theorem t6 (s : Sh) : N.n6.eval (envIU s) = AddSym.N.n6.eval (envI s) := rfl
theorem t7 (s : Sh) : N.n7.eval (envIU s) = AddSym.N.n7.eval (envI s) := rfl
theorem t8 (s : Sh) : N.n8.eval (envIU s) = AddSym.N.n8.eval (envI s) := rfl
theorem t9 (s : Sh) : N.n9.eval (envIU s) = AddSym.N.n9.eval (envI s) := rfl
theorem t10 (s : Sh) : N.n10.eval (envIU s) = AddSym.N.n10.eval (envI s) := rfl
theorem t11 (s : Sh) : N.n11.eval (envIU s) = AddSym.N.n11.eval (envI s) := rfl
theorem t12 (s : Sh) : N.n12.eval (envIU s) = AddSym.N.n12.eval (envI s) := rfl
theorem t13 (s : Sh) : N.n13.eval (envIU s) = AddSym.N.n13.eval (envI s) := rfl
theorem t14 (s : Sh) : N.n14.eval (envIU s) = AddSym.N.n14.eval (envI s) := rfl
theorem t15 (s : Sh) : N.n15.eval (envIU s) = AddSym.N.n15.eval (envI s) := rfl
theorem t16 (s : Sh) : N.n16.eval (envIU s) = AddSym.N.n16.eval (envI s) := rfl
theorem t17 (s : Sh) : N.n17.eval (envIU s) = AddSym.N.n17.eval (envI s) := rfl
theorem t18 (s : Sh) : N.n18.eval (envIU s) = AddSym.N.n18.eval (envI s) := rfl
theorem t19 (s : Sh) : N.n19.eval (envIU s) = AddSym.N.n19.eval (envI s) := rfl
theorem t20 (s : Sh) : N.n20.eval (envIU s) = AddSym.N.n20.eval (envI s) := rfl
theorem t21 (s : Sh) : N.n21.eval (envIU s) = AddSym.N.n21.eval (envI s) := rfl
theorem t22 (s : Sh) : N.n22.eval (envIU s) = AddSym.N.n22.eval (envI s) := rfl
theorem t23 (s : Sh) : N.n23.eval (envIU s) = AddSym.N.n23.eval (envI s) := rfl
theorem t24 (s : Sh) : N.n24.eval (envIU s) = AddSym.N.n24.eval (envI s) := rfl
theorem t25 (s : Sh) : N.n25.eval (envIU s) = AddSym.N.n25.eval (envI s) := rfl
theorem t26 (s : Sh) : N.n26.eval (envIU s) = AddSym.N.n26.eval (envI s) := rfl
theorem t27 (s : Sh) : N.n27.eval (envIU s) = AddSym.N.n27.eval (envI s) := rfl
theorem t28 (s : Sh) : N.n28.eval (envIU s) = AddSym.N.n28.eval (envI s) := rfl
theorem t29 (s : Sh) : N.n29.eval (envIU s) = AddSym.N.n29.eval (envI s) := rfl
theorem t30 (s : Sh) : N.n30.eval (envIU s) = AddSym.N.n30.eval (envI s) := rfl
theorem t31 (s : Sh) : N.n31.eval (envIU s) = AddSym.N.n31.eval (envI s) := rfl
theorem t32 (s : Sh) : N.n32.eval (envIU s) = AddSym.N.n32.eval (envI s) := rfl
theorem t33 (s : Sh) : N.n33.eval (envIU s) = AddSym.N.n33.eval (envI s) := rfl
theorem t34 (s : Sh) : N.n34.eval (envIU s) = AddSym.N.n34.eval (envI s) := rfl
theorem t35 (s : Sh) : N.n35.eval (envIU s) = AddSym.N.n35.eval (envI s) := rfl
theorem t36 (s : Sh) : N.n36.eval (envIU s) = AddSym.N.n36.eval (envI s) := rfl
theorem t37 (s : Sh) : N.n37.eval (envIU s) = AddSym.N.n37.eval (envI s) := rfl
theorem t38 (s : Sh) : N.n38.eval (envIU s) = AddSym.N.n38.eval (envI s) := rfl
theorem t39 (s : Sh) : N.n39.eval (envIU s) = AddSym.N.n39.eval (envI s) := rfl
theorem t40 (s : Sh) : N.n40.eval (envIU s) = AddSym.N.n40.eval (envI s) := rfl
theorem t41 (s : Sh) : N.n41.eval (envIU s) = AddSym.N.n41.eval (envI s) := rfl
theorem t42 (s : Sh) : N.n42.eval (envIU s) = AddSym.N.n42.eval (envI s) := rfl
theorem t43 (s : Sh) : N.n43.eval (envIU s) = AddSym.N.n43.eval (envI s) := rfl
theorem t44 (s : Sh) : N.n44.eval (envIU s) = AddSym.N.n44.eval (envI s) := rfl
theorem t45 (s : Sh) : N.n45.eval (envIU s) = AddSym.N.n45.eval (envI s) := rfl
theorem t46 (s : Sh) : N.n46.eval (envIU s) = AddSym.N.n46.eval (envI s) := rfl
theorem t47 (s : Sh) : N.n47.eval (envIU s) = AddSym.N.n47.eval (envI s) := rfl
theorem t48 (s : Sh) : N.n48.eval (envIU s) = AddSym.N.n48.eval (envI s) := rfl
theorem t49 (s : Sh) : N.n49.eval (envIU s) = AddSym.N.n49.eval (envI s) := rfl
theorem t50 (s : Sh) : N.n50.eval (envIU s) = AddSym.N.n50.eval (envI s) := rfl
theorem t51 (s : Sh) : N.n51.eval (envIU s) = AddSym.N.n51.eval (envI s) := rfl
theorem t52 (s : Sh) : N.n52.eval (envIU s) = AddSym.N.n52.eval (envI s) := rfl
theorem t53 (s : Sh) : N.n53.eval (envIU s) = AddSym.N.n53.eval (envI s) := rfl
theorem t54 (s : Sh) : N.n54.eval (envIU s) = AddSym.N.n54.eval (envI s) := rfl
theorem t55 (s : Sh) : N.n55.eval (envIU s) = AddSym.N.n55.eval (envI s) := rfl
theorem t56 (s : Sh) : N.n56.eval (envIU s) = AddSym.N.n56.eval (envI s) := rfl
theorem t57 (s : Sh) : N.n57.eval (envIU s) = AddSym.N.n57.eval (envI s) := rfl
theorem t58 (s : Sh) : N.n58.eval (envIU s) = AddSym.N.n66.eval (envI s) := rfl
theorem t59 (s : Sh) : N.n59.eval (envIU s) = AddSym.N.n67.eval (envI s) := rfl
theorem t60 (s : Sh) : N.n60.eval (envIU s) = AddSym.N.n68.eval (envI s) := rfl
theorem t61 (s : Sh) : N.n61.eval (envIU s) = AddSym.N.n69.eval (envI s) := rfl
theorem t62 (s : Sh) : N.n62.eval (envIU s) = AddSym.N.n70.eval (envI s) := rfl
theorem t63 (s : Sh) : N.n63.eval (envIU s) = AddSym.N.n71.eval (envI s) := rfl
theorem t64 (s : Sh) : N.n64.eval (envIU s) = AddSym.N.n72.eval (envI s) := rfl
theorem t65 (s : Sh) : N.n65.eval (envIU s) = AddSym.N.n73.eval (envI s) := rfl
theorem t66 (s : Sh) : N.n66.eval (envIU s) = AddSym.N.n74.eval (envI s) := rfl
theorem t67 (s : Sh) : N.n67.eval (envIU s) = AddSym.N.n75.eval (envI s) := rfl
theorem t68 (s : Sh) : N.n68.eval (envIU s) = AddSym.N.n76.eval (envI s) := rfl
theorem t69 (s : Sh) : N.n69.eval (envIU s) = AddSym.N.n77.eval (envI s) := rfl
theorem t70 (s : Sh) : N.n70.eval (envIU s) = AddSym.N.n81.eval (envI s) := rfl
theorem t71 (s : Sh) : N.n71.eval (envIU s) = AddSym.N.n82.eval (envI s) := rfl
theorem t72 (s : Sh) : N.n72.eval (envIU s) = AddSym.N.n83.eval (envI s) := rfl
theorem t73 (s : Sh) : N.n73.eval (envIU s) = AddSym.N.n84.eval (envI s) := rfl
theorem t74 (s : Sh) : N.n74.eval (envIU s) = AddSym.N.n85.eval (envI s) := rfl
theorem t75 (s : Sh) : N.n75.eval (envIU s) = AddSym.N.n86.eval (envI s) := rfl
theorem t76 (s : Sh) : N.n76.eval (envIU s) = AddSym.N.n87.eval (envI s) := rfl
theorem t77 (s : Sh) : N.n77.eval (envIU s) = AddSym.N.n88.eval (envI s) := rfl
theorem t78 (s : Sh) : N.n78.eval (envIU s) = AddSym.N.n89.eval (envI s) := rfl
theorem t79 (s : Sh) : N.n79.eval (envIU s) = AddSym.N.n90.eval (envI s) := rfl
theorem t80 (s : Sh) : N.n80.eval (envIU s) = AddSym.N.n91.eval (envI s) := rfl
theorem t81 (s : Sh) : N.n81.eval (envIU s) = AddSym.N.n92.eval (envI s) := rfl
theorem t82 (s : Sh) : N.n82.eval (envIU s) = AddSym.N.n93.eval (envI s) := rfl
theorem t83 (s : Sh) : N.n83.eval (envIU s) = AddSym.N.n94.eval (envI s) := rfl
theorem t84 (s : Sh) : N.n84.eval (envIU s) = AddSym.N.n95.eval (envI s) := rfl
theorem t85 (s : Sh) : N.n85.eval (envIU s) = AddSym.N.n96.eval (envI s) := rfl
theorem t86 (s : Sh) : N.n86.eval (envIU s) = AddSym.N.n97.eval (envI s) := rfl
theorem t87 (s : Sh) : N.n87.eval (envIU s) = AddSym.N.n98.eval (envI s) := rfl
theorem t88 (s : Sh) : N.n88.eval (envIU s) = AddSym.N.n99.eval (envI s) := rfl
theorem t89 (s : Sh) : N.n89.eval (envIU s) = AddSym.N.n100.eval (envI s) := rfl
theorem t90 (s : Sh) : N.n90.eval (envIU s) = AddSym.N.n101.eval (envI s) := rfl
theorem t91 (s : Sh) : N.n91.eval (envIU s) = AddSym.N.n102.eval (envI s) := rfl
theorem t92 (s : Sh) : N.n92.eval (envIU s) = AddSym.N.n103.eval (envI s) := rfl
theorem t93 (s : Sh) : N.n93.eval (envIU s) = AddSym.N.n104.eval (envI s) := rfl
theorem t94 (s : Sh) : N.n94.eval (envIU s) = AddSym.N.n105.eval (envI s) := rfl
theorem t95 (s : Sh) : N.n95.eval (envIU s) = AddSym.N.n106.eval (envI s) := rfl
theorem t96 (s : Sh) : N.n96.eval (envIU s) = AddSym.N.n107.eval (envI s) := rfl
theorem t97 (s : Sh) : N.n97.eval (envIU s) = AddSym.N.n108.eval (envI s) := rfl
theorem t98 (s : Sh) : N.n98.eval (envIU s) = AddSym.N.n109.eval (envI s) := rfl
theorem t99 (s : Sh) : N.n99.eval (envIU s) = AddSym.N.n110.eval (envI s) := rfl
theorem t100 (s : Sh) : N.n100.eval (envIU s) = AddSym.N.n111.eval (envI s) := rfl
theorem t101 (s : Sh) : N.n101.eval (envIU s) = AddSym.N.n112.eval (envI s) := rfl
theorem t102 (s : Sh) : N.n102.eval (envIU s) = AddSym.N.n113.eval (envI s) := rfl
theorem t103 (s : Sh) : N.n103.eval (envIU s) = AddSym.N.n114.eval (envI s) := rfl
theorem t104 (s : Sh) : N.n104.eval (envIU s) = AddSym.N.n115.eval (envI s) := rfl
theorem t105 (s : Sh) : N.n105.eval (envIU s) = AddSym.N.n116.eval (envI s) := rfl
theorem t106 (s : Sh) : N.n106.eval (envIU s) = AddSym.N.n117.eval (envI s) := rfl
theorem t107 (s : Sh) : N.n107.eval (envIU s) = AddSym.N.n118.eval (envI s) := rfl
theorem t108 (s : Sh) : N.n108.eval (envIU s) = AddSym.N.n119.eval (envI s) := rfl
theorem t109 (s : Sh) : N.n109.eval (envIU s) = AddSym.N.n120.eval (envI s) := rfl
theorem t110 (s : Sh) : N.n110.eval (envIU s) = AddSym.N.n121.eval (envI s) := rfl
theorem t111 (s : Sh) : N.n111.eval (envIU s) = AddSym.N.n122.eval (envI s) := rfl
theorem t112 (s : Sh) : N.n112.eval (envIU s) = AddSym.N.n124.eval (envI s) := rfl
theorem t113 (s : Sh) : N.n113.eval (envIU s) = AddSym.N.n125.eval (envI s) := rfl
theorem t114 (s : Sh) : N.n114.eval (envIU s) = AddSym.N.n126.eval (envI s) := rfl
theorem t115 (s : Sh) : N.n115.eval (envIU s) = AddSym.N.n128.eval (envI s) := rfl
theorem t116 (s : Sh) : N.n116.eval (envIU s) = AddSym.N.n129.eval (envI s) := rfl
theorem t117 (s : Sh) : N.n117.eval (envIU s) = AddSym.N.n130.eval (envI s) := rfl
theorem t118 (s : Sh) : N.n118.eval (envIU s) = AddSym.N.n131.eval (envI s) := rfl
theorem t119 (s : Sh) : N.n119.eval (envIU s) = AddSym.N.n133.eval (envI s) := rfl

/-! The add kernel's evaluation lemmas, carried over. -/
theorem e2 {s : Sh} (h : PreT s) : N.n2.eval (envIU s) = some (256 * s.cx) :=
  (t2 s).trans (AddSym.e2 h)
theorem e4 {s : Sh} (h : PreT s) : N.n4.eval (envIU s) = some s.t :=
  (t4 s).trans (AddSym.e4 h)
theorem e6 {s : Sh} (h : PreT s) : N.n6.eval (envIU s) = some (if s.T ≤ s.t then 1 else 0) :=
  (t6 s).trans (AddSym.e6 h)
theorem e9 {s : Sh} (h : PreT s) : N.n9.eval (envIU s) = some s.W :=
  (t9 s).trans (AddSym.e9 h)
theorem e11 {s : Sh} (h : PreT s) : N.n11.eval (envIU s) = some s.W :=
  (t11 s).trans (AddSym.e11 h)
theorem e12 {s : Sh} (h : PreT s) : N.n12.eval (envIU s) = some s.q :=
  (t12 s).trans (AddSym.e12 h)
theorem e13 {s : Sh} (h : PreT s) : N.n13.eval (envIU s) = some (s.q * s.W) :=
  (t13 s).trans (AddSym.e13 h)
theorem e14 {s : Sh} (h : PreT s) : N.n14.eval (envIU s) = some s.r :=
  (t14 s).trans (AddSym.e14 h)
theorem e16 {s : Sh} (h : PreT s) : N.n16.eval (envIU s) = some (8 * s.r) :=
  (t16 s).trans (AddSym.e16 h)
theorem e17 {s : Sh} (h : PreT s) : N.n17.eval (envIU s) = some (8 * s.r) :=
  (t17 s).trans (AddSym.e17 h)
theorem e21 {s : Sh} (h : PreT s) : N.n21.eval (envIU s) = some 0 :=
  (t21 s).trans (AddSym.e21 h)
theorem e23 {s : Sh} (h : PreT s) : N.n23.eval (envIU s) = some 0 :=
  (t23 s).trans (AddSym.e23 h)
theorem e25 {s : Sh} (h : PreT s) : N.n25.eval (envIU s) = some 0 :=
  (t25 s).trans (AddSym.e25 h)
theorem e26 {s : Sh} (h : PreT s) : N.n26.eval (envIU s) = some s.q :=
  (t26 s).trans (AddSym.e26 h)
theorem e31 {s : Sh} (h : PreW s) : N.n31.eval (envIU s) = some s.P :=
  (t31 s).trans (AddSym.e31 h)
theorem e32 {s : Sh} (h : PreW s) : N.n32.eval (envIU s) = some (s.P / 2) :=
  (t32 s).trans (AddSym.e32 h)
theorem e34 {s : Sh} (h : PreW s) : N.n34.eval (envIU s) = some 0 :=
  (t34 s).trans (AddSym.e34 h)
theorem e36 {s : Sh} (h : PreW s) : N.n36.eval (envIU s) = some 0 :=
  (t36 s).trans (AddSym.e36 h)
theorem e37 {s : Sh} (h : PreW s) : N.n37.eval (envIU s) = some (s.P / 2) :=
  (t37 s).trans (AddSym.e37 h)
theorem e39 {s : Sh} (h : PreW s) : N.n39.eval (envIU s) = some (s.P / 2) :=
  (t39 s).trans (AddSym.e39 h)
theorem e40 {s : Sh} (h : PreW s) : N.n40.eval (envIU s) = some 0 :=
  (t40 s).trans (AddSym.e40 h)
theorem e41 {s : Sh} (h : PreW s) : N.n41.eval (envIU s) = some (8 * s.r) :=
  (t41 s).trans (AddSym.e41 h)
theorem e42 {s : Sh} (h : PreW s) : N.n42.eval (envIU s) = some 0 :=
  (t42 s).trans (AddSym.e42 h)
theorem e45 {s : Sh} (h : PreW s) : N.n45.eval (envIU s) = some s.n :=
  (t45 s).trans (AddSym.e45 h)
theorem e47 {s : Sh} (h : PreW s) : N.n47.eval (envIU s) = some (if s.n < 8 * s.r + 8 then 1 else 0) :=
  (t47 s).trans (AddSym.e47 h)
theorem e52 {s : Sh} (h : PreW s) : N.n52.eval (envIU s) = some s.A :=
  (t52 s).trans (AddSym.e52 h)
theorem e53 {s : Sh} (h : PreW s) : N.n53.eval (envIU s) = some (16 * s.r) :=
  (t53 s).trans (AddSym.e53 h)
theorem e54 {s : Sh} (h : PreW s) : N.n54.eval (envIU s) = some (s.A + 16 * s.r) :=
  (t54 s).trans (AddSym.e54 h)
theorem e57 {s : Sh} (h : PreW s) : N.n57.eval (envIU s) = some 0 :=
  (t57 s).trans (AddSym.e57 h)
theorem e58 {s : Sh} (h : PreW s) : N.n58.eval (envIU s) = some (s.P + 16 * s.r) :=
  (t58 s).trans (AddSym.e66 h)
theorem e61 {s : Sh} (h : PreW s) : N.n61.eval (envIU s) = some (s.P + 16 * s.r) :=
  (t61 s).trans (AddSym.e69 h)
theorem e63 {s : Sh} (h : PreW s) : N.n63.eval (envIU s) = some ((s.P + 16 * s.r) + 4) :=
  (t63 s).trans (AddSym.e71 h)
theorem e64 {s : Sh} (h : PreW s) : N.n64.eval (envIU s) = some ((s.P + 16 * s.r) + 8) :=
  (t64 s).trans (AddSym.e72 h)
theorem e66 {s : Sh} (h : PreW s) : N.n66.eval (envIU s) = some ((s.P + 16 * s.r) + 12) :=
  (t66 s).trans (AddSym.e74 h)
theorem e67 {s : Sh} (h : PreW s) : N.n67.eval (envIU s) = some ((s.A + 16 * s.r) + 4) :=
  (t67 s).trans (AddSym.e75 h)
theorem e68 {s : Sh} (h : PreW s) : N.n68.eval (envIU s) = some ((s.A + 16 * s.r) + 8) :=
  (t68 s).trans (AddSym.e76 h)
theorem e69 {s : Sh} (h : PreW s) : N.n69.eval (envIU s) = some ((s.A + 16 * s.r) + 12) :=
  (t69 s).trans (AddSym.e77 h)
theorem e71 {s : Sh} (h : PreW s) : N.n71.eval (envIU s) = some (if s.n ≤ 8 * s.r then 1 else 0) :=
  (t71 s).trans (AddSym.e82 h)
theorem e76 {s : Sh} (h : PreW s) : N.n76.eval (envIU s) = some (if s.n ≤ 8 * s.r + 1 then 1 else 0) :=
  (t76 s).trans (AddSym.e87 h)
theorem e81 {s : Sh} (h : PreW s) : N.n81.eval (envIU s) = some (if s.n ≤ 8 * s.r + 2 then 1 else 0) :=
  (t81 s).trans (AddSym.e92 h)
theorem e86 {s : Sh} (h : PreW s) : N.n86.eval (envIU s) = some (if s.n ≤ 8 * s.r + 3 then 1 else 0) :=
  (t86 s).trans (AddSym.e97 h)
theorem e91 {s : Sh} (h : PreW s) : N.n91.eval (envIU s) = some (if s.n ≤ 8 * s.r + 4 then 1 else 0) :=
  (t91 s).trans (AddSym.e102 h)
theorem e97 {s : Sh} (h : PreW s) : N.n97.eval (envIU s) = some (if s.n ≤ 8 * s.r + 5 then 1 else 0) :=
  (t97 s).trans (AddSym.e108 h)
theorem e103 {s : Sh} (h : PreW s) : N.n103.eval (envIU s) = some (if s.n ≤ 8 * s.r + 6 then 1 else 0) :=
  (t103 s).trans (AddSym.e114 h)
theorem e109 {s : Sh} (h : PreW s) : N.n109.eval (envIU s) = some (if s.n ≤ 8 * s.r + 7 then 1 else 0) :=
  (t109 s).trans (AddSym.e120 h)
theorem e110 {s : Sh} (h : PreW s) : N.n110.eval (envIU s) = some ((s.P + 16 * s.r) + 2) :=
  (t110 s).trans (AddSym.e121 h)
theorem e111 {s : Sh} (h : PreW s) : N.n111.eval (envIU s) = some ((s.A + 16 * s.r) + 2) :=
  (t111 s).trans (AddSym.e122 h)
theorem e112 {s : Sh} (h : PreW s) : N.n112.eval (envIU s) = some ((s.P + 16 * s.r) + 4) :=
  (t112 s).trans (AddSym.e124 h)
theorem e113 {s : Sh} (h : PreW s) : N.n113.eval (envIU s) = some ((s.P + 16 * s.r) + 6) :=
  (t113 s).trans (AddSym.e125 h)
theorem e114 {s : Sh} (h : PreW s) : N.n114.eval (envIU s) = some ((s.A + 16 * s.r) + 6) :=
  (t114 s).trans (AddSym.e126 h)
theorem e115 {s : Sh} (h : PreW s) : N.n115.eval (envIU s) = some ((s.P + 16 * s.r) + 8) :=
  (t115 s).trans (AddSym.e128 h)
theorem e117 {s : Sh} (h : PreW s) : N.n117.eval (envIU s) = some ((s.P + 16 * s.r) + 10) :=
  (t117 s).trans (AddSym.e130 h)
theorem e118 {s : Sh} (h : PreW s) : N.n118.eval (envIU s) = some ((s.A + 16 * s.r) + 10) :=
  (t118 s).trans (AddSym.e131 h)
theorem e119 {s : Sh} (h : PreW s) : N.n119.eval (envIU s) = some ((s.P + 16 * s.r) + 12) :=
  (t119 s).trans (AddSym.e133 h)

end Sol.UnSym
