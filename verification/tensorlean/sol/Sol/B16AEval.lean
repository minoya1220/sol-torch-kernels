import Sol.B16ANodes
import Sol.B16BEval

/-! # Address facts for the 16-bit kernel whose first input is broadcast along the row

This kernel is the second-input-broadcast kernel (`B16BEval.lean`) with the roles of the two input
pointers and their row strides exchanged: the vector input is read through parameters 8 and 44, the
broadcast one through 0 and 40. For a shape `s` in which `s.a`, `s.sa` are the vector input's and
`s.b`, `s.sb` the broadcast input's (as in `B16B`), the thread's environment is `envA s`, which puts
`s.a` at offset 8 and `s.b` at offset 0. Each of this kernel's address terms evaluates under `envA s`
exactly as the matching `B16B` term does under `envI s` (`rfl`), so every `B16B` lemma carries over. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.B16A
open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B PreT PreW envI qW)
open Sol.B16B (dupA bS)
open IntEval

/-- The shape with the two inputs' pointers and row strides exchanged. -/
def swapAB (s : Sh) : Sh := ⟨s.cx, s.tid, s.b, s.a, s.o, s.n, s.W, s.T, s.sb, s.sa, s.so⟩

/-- The thread's environment: the vector input at offset 8, the broadcast input at offset 0. -/
def envA (s : Sh) : Var → Option ℤ := envI (swapAB s)

theorem t0 (s : Sh) : N.n0.eval (envA s) = B16B.N.n0.eval (envI s) := rfl
theorem t1 (s : Sh) : N.n1.eval (envA s) = B16B.N.n1.eval (envI s) := rfl
theorem t2 (s : Sh) : N.n2.eval (envA s) = B16B.N.n2.eval (envI s) := rfl
theorem t3 (s : Sh) : N.n3.eval (envA s) = B16B.N.n3.eval (envI s) := rfl
theorem t4 (s : Sh) : N.n4.eval (envA s) = B16B.N.n4.eval (envI s) := rfl
theorem t5 (s : Sh) : N.n5.eval (envA s) = B16B.N.n5.eval (envI s) := rfl
theorem t6 (s : Sh) : N.n6.eval (envA s) = B16B.N.n6.eval (envI s) := rfl
theorem t7 (s : Sh) : N.n7.eval (envA s) = B16B.N.n7.eval (envI s) := rfl
theorem t8 (s : Sh) : N.n8.eval (envA s) = B16B.N.n8.eval (envI s) := rfl
theorem t9 (s : Sh) : N.n9.eval (envA s) = B16B.N.n9.eval (envI s) := rfl
theorem t10 (s : Sh) : N.n10.eval (envA s) = B16B.N.n10.eval (envI s) := rfl
theorem t11 (s : Sh) : N.n11.eval (envA s) = B16B.N.n11.eval (envI s) := rfl
theorem t12 (s : Sh) : N.n12.eval (envA s) = B16B.N.n12.eval (envI s) := rfl
theorem t13 (s : Sh) : N.n13.eval (envA s) = B16B.N.n13.eval (envI s) := rfl
theorem t14 (s : Sh) : N.n14.eval (envA s) = B16B.N.n14.eval (envI s) := rfl
theorem t15 (s : Sh) : N.n15.eval (envA s) = B16B.N.n15.eval (envI s) := rfl
theorem t16 (s : Sh) : N.n16.eval (envA s) = B16B.N.n16.eval (envI s) := rfl
theorem t17 (s : Sh) : N.n17.eval (envA s) = B16B.N.n17.eval (envI s) := rfl
theorem t18 (s : Sh) : N.n18.eval (envA s) = B16B.N.n18.eval (envI s) := rfl
theorem t19 (s : Sh) : N.n19.eval (envA s) = B16B.N.n19.eval (envI s) := rfl
theorem t20 (s : Sh) : N.n20.eval (envA s) = B16B.N.n20.eval (envI s) := rfl
theorem t21 (s : Sh) : N.n21.eval (envA s) = B16B.N.n21.eval (envI s) := rfl
theorem t22 (s : Sh) : N.n22.eval (envA s) = B16B.N.n22.eval (envI s) := rfl
theorem t23 (s : Sh) : N.n23.eval (envA s) = B16B.N.n23.eval (envI s) := rfl
theorem t24 (s : Sh) : N.n24.eval (envA s) = B16B.N.n24.eval (envI s) := rfl
theorem t25 (s : Sh) : N.n25.eval (envA s) = B16B.N.n25.eval (envI s) := rfl
theorem t26 (s : Sh) : N.n26.eval (envA s) = B16B.N.n26.eval (envI s) := rfl
theorem t27 (s : Sh) : N.n27.eval (envA s) = B16B.N.n27.eval (envI s) := rfl
theorem t28 (s : Sh) : N.n28.eval (envA s) = B16B.N.n28.eval (envI s) := rfl
theorem t29 (s : Sh) : N.n29.eval (envA s) = B16B.N.n29.eval (envI s) := rfl
theorem t30 (s : Sh) : N.n30.eval (envA s) = B16B.N.n30.eval (envI s) := rfl
theorem t31 (s : Sh) : N.n31.eval (envA s) = B16B.N.n31.eval (envI s) := rfl
theorem t32 (s : Sh) : N.n32.eval (envA s) = B16B.N.n32.eval (envI s) := rfl
theorem t33 (s : Sh) : N.n33.eval (envA s) = B16B.N.n33.eval (envI s) := rfl
theorem t34 (s : Sh) : N.n34.eval (envA s) = B16B.N.n34.eval (envI s) := rfl
theorem t35 (s : Sh) : N.n35.eval (envA s) = B16B.N.n35.eval (envI s) := rfl
theorem t36 (s : Sh) : N.n36.eval (envA s) = B16B.N.n36.eval (envI s) := rfl
theorem t37 (s : Sh) : N.n37.eval (envA s) = B16B.N.n37.eval (envI s) := rfl
theorem t38 (s : Sh) : N.n38.eval (envA s) = B16B.N.n38.eval (envI s) := rfl
theorem t39 (s : Sh) : N.n39.eval (envA s) = B16B.N.n39.eval (envI s) := rfl
theorem t40 (s : Sh) : N.n40.eval (envA s) = B16B.N.n40.eval (envI s) := rfl
theorem t41 (s : Sh) : N.n41.eval (envA s) = B16B.N.n41.eval (envI s) := rfl
theorem t42 (s : Sh) : N.n42.eval (envA s) = B16B.N.n42.eval (envI s) := rfl
theorem t43 (s : Sh) : N.n43.eval (envA s) = B16B.N.n43.eval (envI s) := rfl
theorem t44 (s : Sh) : N.n44.eval (envA s) = B16B.N.n44.eval (envI s) := rfl
theorem t45 (s : Sh) : N.n45.eval (envA s) = B16B.N.n45.eval (envI s) := rfl
theorem t46 (s : Sh) : N.n46.eval (envA s) = B16B.N.n46.eval (envI s) := rfl
theorem t47 (s : Sh) : N.n47.eval (envA s) = B16B.N.n47.eval (envI s) := rfl
theorem t48 (s : Sh) : N.n48.eval (envA s) = B16B.N.n48.eval (envI s) := rfl
theorem t49 (s : Sh) : N.n49.eval (envA s) = B16B.N.n49.eval (envI s) := rfl
theorem t50 (s : Sh) : N.n50.eval (envA s) = B16B.N.n50.eval (envI s) := rfl
theorem t51 (s : Sh) : N.n51.eval (envA s) = B16B.N.n51.eval (envI s) := rfl
theorem t52 (s : Sh) : N.n52.eval (envA s) = B16B.N.n52.eval (envI s) := rfl
theorem t53 (s : Sh) : N.n53.eval (envA s) = B16B.N.n53.eval (envI s) := rfl
theorem t54 (s : Sh) : N.n54.eval (envA s) = B16B.N.n54.eval (envI s) := rfl
theorem t55 (s : Sh) : N.n55.eval (envA s) = B16B.N.n55.eval (envI s) := rfl
theorem t56 (s : Sh) : N.n56.eval (envA s) = B16B.N.n56.eval (envI s) := rfl
theorem t57 (s : Sh) : N.n57.eval (envA s) = B16B.N.n57.eval (envI s) := rfl
theorem t58 (s : Sh) : N.n58.eval (envA s) = B16B.N.n58.eval (envI s) := rfl
theorem t59 (s : Sh) : N.n59.eval (envA s) = B16B.N.n59.eval (envI s) := rfl
theorem t60 (s : Sh) : N.n60.eval (envA s) = B16B.N.n60.eval (envI s) := rfl
theorem t61 (s : Sh) : N.n61.eval (envA s) = B16B.N.n61.eval (envI s) := rfl
theorem t62 (s : Sh) : N.n62.eval (envA s) = B16B.N.n62.eval (envI s) := rfl
theorem t63 (s : Sh) : N.n63.eval (envA s) = B16B.N.n63.eval (envI s) := rfl
theorem t64 (s : Sh) : N.n64.eval (envA s) = B16B.N.n64.eval (envI s) := rfl
theorem t65 (s : Sh) : N.n65.eval (envA s) = B16B.N.n65.eval (envI s) := rfl
theorem t66 (s : Sh) : N.n66.eval (envA s) = B16B.N.n66.eval (envI s) := rfl
theorem t67 (s : Sh) : N.n67.eval (envA s) = B16B.N.n70.eval (envI s) := rfl
theorem t68 (s : Sh) : N.n68.eval (envA s) = B16B.N.n71.eval (envI s) := rfl
theorem t69 (s : Sh) : N.n69.eval (envA s) = B16B.N.n72.eval (envI s) := rfl
theorem t70 (s : Sh) : N.n70.eval (envA s) = B16B.N.n73.eval (envI s) := rfl
theorem t71 (s : Sh) : N.n71.eval (envA s) = B16B.N.n74.eval (envI s) := rfl
theorem t72 (s : Sh) : N.n72.eval (envA s) = B16B.N.n67.eval (envI s) := rfl
theorem t73 (s : Sh) : N.n73.eval (envA s) = B16B.N.n68.eval (envI s) := rfl
theorem t74 (s : Sh) : N.n74.eval (envA s) = B16B.N.n69.eval (envI s) := rfl
theorem t75 (s : Sh) : N.n75.eval (envA s) = B16B.N.n75.eval (envI s) := rfl
theorem t76 (s : Sh) : N.n76.eval (envA s) = B16B.N.n76.eval (envI s) := rfl
theorem t77 (s : Sh) : N.n77.eval (envA s) = B16B.N.n77.eval (envI s) := rfl
theorem t78 (s : Sh) : N.n78.eval (envA s) = B16B.N.n78.eval (envI s) := rfl
theorem t79 (s : Sh) : N.n79.eval (envA s) = B16B.N.n79.eval (envI s) := rfl
theorem t80 (s : Sh) : N.n80.eval (envA s) = B16B.N.n80.eval (envI s) := rfl
theorem t81 (s : Sh) : N.n81.eval (envA s) = B16B.N.n81.eval (envI s) := rfl
theorem t82 (s : Sh) : N.n82.eval (envA s) = B16B.N.n82.eval (envI s) := rfl
theorem t83 (s : Sh) : N.n83.eval (envA s) = B16B.N.n83.eval (envI s) := rfl
theorem t84 (s : Sh) : N.n84.eval (envA s) = B16B.N.n84.eval (envI s) := rfl
theorem t85 (s : Sh) : N.n85.eval (envA s) = B16B.N.n85.eval (envI s) := rfl
theorem t86 (s : Sh) : N.n86.eval (envA s) = B16B.N.n86.eval (envI s) := rfl
theorem t87 (s : Sh) : N.n87.eval (envA s) = B16B.N.n87.eval (envI s) := rfl
theorem t88 (s : Sh) : N.n88.eval (envA s) = B16B.N.n88.eval (envI s) := rfl
theorem t89 (s : Sh) : N.n89.eval (envA s) = B16B.N.n89.eval (envI s) := rfl
theorem t90 (s : Sh) : N.n90.eval (envA s) = B16B.N.n90.eval (envI s) := rfl
theorem t91 (s : Sh) : N.n91.eval (envA s) = B16B.N.n91.eval (envI s) := rfl
theorem t92 (s : Sh) : N.n92.eval (envA s) = B16B.N.n92.eval (envI s) := rfl
theorem t93 (s : Sh) : N.n93.eval (envA s) = B16B.N.n93.eval (envI s) := rfl
theorem t94 (s : Sh) : N.n94.eval (envA s) = B16B.N.n94.eval (envI s) := rfl
theorem t95 (s : Sh) : N.n95.eval (envA s) = B16B.N.n95.eval (envI s) := rfl
theorem t96 (s : Sh) : N.n96.eval (envA s) = B16B.N.n96.eval (envI s) := rfl
theorem t97 (s : Sh) : N.n97.eval (envA s) = B16B.N.n97.eval (envI s) := rfl
theorem t98 (s : Sh) : N.n98.eval (envA s) = B16B.N.n98.eval (envI s) := rfl
theorem t99 (s : Sh) : N.n99.eval (envA s) = B16B.N.n99.eval (envI s) := rfl
theorem t100 (s : Sh) : N.n100.eval (envA s) = B16B.N.n100.eval (envI s) := rfl
theorem t101 (s : Sh) : N.n101.eval (envA s) = B16B.N.n101.eval (envI s) := rfl
theorem t102 (s : Sh) : N.n102.eval (envA s) = B16B.N.n102.eval (envI s) := rfl
theorem t103 (s : Sh) : N.n103.eval (envA s) = B16B.N.n103.eval (envI s) := rfl
theorem t104 (s : Sh) : N.n104.eval (envA s) = B16B.N.n104.eval (envI s) := rfl
theorem t105 (s : Sh) : N.n105.eval (envA s) = B16B.N.n105.eval (envI s) := rfl
theorem t106 (s : Sh) : N.n106.eval (envA s) = B16B.N.n106.eval (envI s) := rfl
theorem t107 (s : Sh) : N.n107.eval (envA s) = B16B.N.n107.eval (envI s) := rfl
theorem t108 (s : Sh) : N.n108.eval (envA s) = B16B.N.n108.eval (envI s) := rfl
theorem t109 (s : Sh) : N.n109.eval (envA s) = B16B.N.n109.eval (envI s) := rfl
theorem t110 (s : Sh) : N.n110.eval (envA s) = B16B.N.n110.eval (envI s) := rfl
theorem t111 (s : Sh) : N.n111.eval (envA s) = B16B.N.n111.eval (envI s) := rfl
theorem t112 (s : Sh) : N.n112.eval (envA s) = B16B.N.n112.eval (envI s) := rfl
theorem t113 (s : Sh) : N.n113.eval (envA s) = B16B.N.n113.eval (envI s) := rfl
theorem t114 (s : Sh) : N.n114.eval (envA s) = B16B.N.n114.eval (envI s) := rfl
theorem t115 (s : Sh) : N.n115.eval (envA s) = B16B.N.n115.eval (envI s) := rfl
theorem t116 (s : Sh) : N.n116.eval (envA s) = B16B.N.n116.eval (envI s) := rfl
theorem t117 (s : Sh) : N.n117.eval (envA s) = B16B.N.n117.eval (envI s) := rfl
theorem t118 (s : Sh) : N.n118.eval (envA s) = B16B.N.n118.eval (envI s) := rfl
theorem t119 (s : Sh) : N.n119.eval (envA s) = B16B.N.n119.eval (envI s) := rfl
theorem t120 (s : Sh) : N.n120.eval (envA s) = B16B.N.n120.eval (envI s) := rfl
theorem t121 (s : Sh) : N.n121.eval (envA s) = B16B.N.n121.eval (envI s) := rfl
theorem t122 (s : Sh) : N.n122.eval (envA s) = B16B.N.n122.eval (envI s) := rfl
theorem t123 (s : Sh) : N.n123.eval (envA s) = B16B.N.n123.eval (envI s) := rfl
theorem t124 (s : Sh) : N.n124.eval (envA s) = B16B.N.n124.eval (envI s) := rfl
theorem t125 (s : Sh) : N.n125.eval (envA s) = B16B.N.n125.eval (envI s) := rfl
theorem t126 (s : Sh) : N.n126.eval (envA s) = B16B.N.n126.eval (envI s) := rfl

theorem e2 {s : Sh} (h : PreT s) : N.n2.eval (envA s) = some (256 * s.cx) :=
  (t2 s).trans (B16B.e2 h)
theorem e4 {s : Sh} (h : PreT s) : N.n4.eval (envA s) = some s.t :=
  (t4 s).trans (B16B.e4 h)
theorem e6 {s : Sh} (h : PreT s) : N.n6.eval (envA s) = some (if s.T ≤ s.t then 1 else 0) :=
  (t6 s).trans (B16B.e6 h)
theorem e9 {s : Sh} (h : PreT s) : N.n9.eval (envA s) = some s.W :=
  (t9 s).trans (B16B.e9 h)
theorem e11 {s : Sh} (h : PreT s) : N.n11.eval (envA s) = some s.W :=
  (t11 s).trans (B16B.e11 h)
theorem e12 {s : Sh} (h : PreT s) : N.n12.eval (envA s) = some s.q :=
  (t12 s).trans (B16B.e12 h)
theorem e13 {s : Sh} (h : PreT s) : N.n13.eval (envA s) = some (s.q * s.W) :=
  (t13 s).trans (B16B.e13 h)
theorem e14 {s : Sh} (h : PreT s) : N.n14.eval (envA s) = some s.r :=
  (t14 s).trans (B16B.e14 h)
theorem e16 {s : Sh} (h : PreT s) : N.n16.eval (envA s) = some (8 * s.r) :=
  (t16 s).trans (B16B.e16 h)
theorem e17 {s : Sh} (h : PreT s) : N.n17.eval (envA s) = some (8 * s.r) :=
  (t17 s).trans (B16B.e17 h)
theorem e21 {s : Sh} (h : PreT s) : N.n21.eval (envA s) = some 0 :=
  (t21 s).trans (B16B.e21 h)
theorem e23 {s : Sh} (h : PreT s) : N.n23.eval (envA s) = some 0 :=
  (t23 s).trans (B16B.e23 h)
theorem e25 {s : Sh} (h : PreT s) : N.n25.eval (envA s) = some 0 :=
  (t25 s).trans (B16B.e25 h)
theorem e26 {s : Sh} (h : PreT s) : N.n26.eval (envA s) = some s.q :=
  (t26 s).trans (B16B.e26 h)
theorem e31 {s : Sh} (h : PreW (dupA s)) : N.n31.eval (envA s) = some s.P :=
  (t31 s).trans (B16B.e31 h)
theorem e52 {s : Sh} (h : PreW (dupA s)) : N.n52.eval (envA s) = some s.A :=
  (t52 s).trans (B16B.e52 h)
theorem e32 {s : Sh} (h : PreW (dupA s)) : N.n32.eval (envA s) = some (s.P / 2) :=
  (t32 s).trans (B16B.e32 h)
theorem e34 {s : Sh} (h : PreW (dupA s)) : N.n34.eval (envA s) = some 0 :=
  (t34 s).trans (B16B.e34 h)
theorem e36 {s : Sh} (h : PreW (dupA s)) : N.n36.eval (envA s) = some 0 :=
  (t36 s).trans (B16B.e36 h)
theorem e37 {s : Sh} (h : PreW (dupA s)) : N.n37.eval (envA s) = some (s.P / 2) :=
  (t37 s).trans (B16B.e37 h)
theorem e39 {s : Sh} (h : PreW (dupA s)) : N.n39.eval (envA s) = some (s.P / 2) :=
  (t39 s).trans (B16B.e39 h)
theorem e40 {s : Sh} (h : PreW (dupA s)) : N.n40.eval (envA s) = some 0 :=
  (t40 s).trans (B16B.e40 h)
theorem e41 {s : Sh} (h : PreW (dupA s)) : N.n41.eval (envA s) = some (8 * s.r) :=
  (t41 s).trans (B16B.e41 h)
theorem e45 {s : Sh} (h : PreW (dupA s)) : N.n45.eval (envA s) = some s.n :=
  (t45 s).trans (B16B.e45 h)
theorem e42 {s : Sh} (h : PreW (dupA s)) : N.n42.eval (envA s) = some 0 :=
  (t42 s).trans (B16B.e42 h)
theorem e47 {s : Sh} (h : PreW (dupA s)) : N.n47.eval (envA s) = some (if s.n < 8 * s.r + 8 then 1 else 0) :=
  (t47 s).trans (B16B.e47 h)
theorem e53 {s : Sh} (h : PreW (dupA s)) : N.n53.eval (envA s) = some (16 * s.r) :=
  (t53 s).trans (B16B.e53 h)
theorem e54 {s : Sh} (h : PreW (dupA s)) : N.n54.eval (envA s) = some (s.A + 16 * s.r) :=
  (t54 s).trans (B16B.e54 h)
theorem e58 {s : Sh} (h : PreW (dupA s)) : N.n58.eval (envA s) = some (s.P + 16 * s.r) :=
  (t58 s).trans (B16B.e58 h)
theorem e57 {s : Sh} (h : PreW (dupA s)) : N.n57.eval (envA s) = some 0 :=
  (t57 s).trans (B16B.e57 h)
theorem e61 {s : Sh} (h : PreW (dupA s)) : N.n61.eval (envA s) = some (s.P + 16 * s.r) :=
  (t61 s).trans (B16B.e61 h)
theorem e76 {s : Sh} (h : PreW (dupA s)) : N.n76.eval (envA s) = some (if s.n ≤ 8 * s.r then 1 else 0) :=
  (t76 s).trans (B16B.e76 h)
theorem e81 {s : Sh} (h : PreW (dupA s)) : N.n81.eval (envA s) = some (if s.n ≤ 8 * s.r + 1 then 1 else 0) :=
  (t81 s).trans (B16B.e81 h)
theorem e86 {s : Sh} (h : PreW (dupA s)) : N.n86.eval (envA s) = some (if s.n ≤ 8 * s.r + 2 then 1 else 0) :=
  (t86 s).trans (B16B.e86 h)
theorem e91 {s : Sh} (h : PreW (dupA s)) : N.n91.eval (envA s) = some (if s.n ≤ 8 * s.r + 3 then 1 else 0) :=
  (t91 s).trans (B16B.e91 h)
theorem e96 {s : Sh} (h : PreW (dupA s)) : N.n96.eval (envA s) = some (if s.n ≤ 8 * s.r + 4 then 1 else 0) :=
  (t96 s).trans (B16B.e96 h)
theorem e102 {s : Sh} (h : PreW (dupA s)) : N.n102.eval (envA s) = some (if s.n ≤ 8 * s.r + 5 then 1 else 0) :=
  (t102 s).trans (B16B.e102 h)
theorem e108 {s : Sh} (h : PreW (dupA s)) : N.n108.eval (envA s) = some (if s.n ≤ 8 * s.r + 6 then 1 else 0) :=
  (t108 s).trans (B16B.e108 h)
theorem e114 {s : Sh} (h : PreW (dupA s)) : N.n114.eval (envA s) = some (if s.n ≤ 8 * s.r + 7 then 1 else 0) :=
  (t114 s).trans (B16B.e114 h)
theorem e63 {s : Sh} (h : PreW (dupA s)) : N.n63.eval (envA s) = some ((s.P + 16 * s.r) + 4) :=
  (t63 s).trans (B16B.e63 h)
theorem e64 {s : Sh} (h : PreW (dupA s)) : N.n64.eval (envA s) = some ((s.P + 16 * s.r) + 8) :=
  (t64 s).trans (B16B.e64 h)
theorem e66 {s : Sh} (h : PreW (dupA s)) : N.n66.eval (envA s) = some ((s.P + 16 * s.r) + 12) :=
  (t66 s).trans (B16B.e66 h)
theorem e72 {s : Sh} (h : PreW (dupA s)) : N.n72.eval (envA s) = some ((s.A + 16 * s.r) + 4) :=
  (t72 s).trans (B16B.e67 h)
theorem e73 {s : Sh} (h : PreW (dupA s)) : N.n73.eval (envA s) = some ((s.A + 16 * s.r) + 8) :=
  (t73 s).trans (B16B.e68 h)
theorem e74 {s : Sh} (h : PreW (dupA s)) : N.n74.eval (envA s) = some ((s.A + 16 * s.r) + 12) :=
  (t74 s).trans (B16B.e69 h)
theorem e116 {s : Sh} (h : PreW (dupA s)) : N.n116.eval (envA s) = some ((s.A + 16 * s.r) + 2) :=
  (t116 s).trans (B16B.e116 h)
theorem e119 {s : Sh} (h : PreW (dupA s)) : N.n119.eval (envA s) = some ((s.A + 16 * s.r) + 6) :=
  (t119 s).trans (B16B.e119 h)
theorem e123 {s : Sh} (h : PreW (dupA s)) : N.n123.eval (envA s) = some ((s.A + 16 * s.r) + 10) :=
  (t123 s).trans (B16B.e123 h)
theorem e115 {s : Sh} (h : PreW (dupA s)) : N.n115.eval (envA s) = some ((s.P + 16 * s.r) + 2) :=
  (t115 s).trans (B16B.e115 h)
theorem e117 {s : Sh} (h : PreW (dupA s)) : N.n117.eval (envA s) = some ((s.P + 16 * s.r) + 4) :=
  (t117 s).trans (B16B.e117 h)
theorem e118 {s : Sh} (h : PreW (dupA s)) : N.n118.eval (envA s) = some ((s.P + 16 * s.r) + 6) :=
  (t118 s).trans (B16B.e118 h)
theorem e120 {s : Sh} (h : PreW (dupA s)) : N.n120.eval (envA s) = some ((s.P + 16 * s.r) + 8) :=
  (t120 s).trans (B16B.e120 h)
theorem e122 {s : Sh} (h : PreW (dupA s)) : N.n122.eval (envA s) = some ((s.P + 16 * s.r) + 10) :=
  (t122 s).trans (B16B.e122 h)
theorem e124 {s : Sh} (h : PreW (dupA s)) : N.n124.eval (envA s) = some ((s.P + 16 * s.r) + 12) :=
  (t124 s).trans (B16B.e124 h)

theorem e71 {s : Sh} (h : PreT s) (hs0 : 0 ≤ s.sb) (hs1 : s.sb < 2 ^ 31) (hq : s.q * s.sb < 2 ^ 31)
    (hb0 : 0 ≤ s.b) (hend : s.b + 2 * (s.q * s.sb) + 16 * s.W + 64 < 2 ^ 62) :
    N.n71.eval (envA s) = some (bS s) :=
  (t71 s).trans (B16B.e74 h hs0 hs1 hq hb0 hend)

end Sol.B16A
