import Sol.F32ANodes
import Sol.F32BEval

/-! # Address facts for the fp32 kernel whose first input is broadcast along the row

This kernel is the second-input-broadcast kernel (`F32BEval.lean`) with the roles of the two input
pointers and their row strides exchanged: the vector input is read through parameters 8 and 44, the
broadcast one through 0 and 40. So for a shape `s` in which `s.a`, `s.sa` are the vector input's and
`s.b`, `s.sb` the broadcast input's (as in `F32B`), the thread's environment is `envA s`, which puts
`s.a` at offset 8 and `s.b` at offset 0. Each of this kernel's address terms evaluates under `envA s`
exactly as the matching `F32B` term does under `envI s` (`rfl`), so every `F32B` lemma carries over. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.F32A
open Sol.F32 Sol.F32B IntEval

/-- The shape with the two inputs' pointers and row strides exchanged. -/
def swapAB (s : Sh) : Sh := ⟨s.cx, s.tid, s.b, s.a, s.o, s.n, s.W, s.T, s.sb, s.sa, s.so⟩

/-- The thread's environment: the vector input at offset 8, the broadcast input at offset 0. -/
def envA (s : Sh) : Var → Option ℤ := envI (swapAB s)

theorem t0 (s : Sh) : N.n0.eval (envA s) = F32B.N.n0.eval (envI s) := rfl
theorem t1 (s : Sh) : N.n1.eval (envA s) = F32B.N.n1.eval (envI s) := rfl
theorem t2 (s : Sh) : N.n2.eval (envA s) = F32B.N.n2.eval (envI s) := rfl
theorem t3 (s : Sh) : N.n3.eval (envA s) = F32B.N.n3.eval (envI s) := rfl
theorem t4 (s : Sh) : N.n4.eval (envA s) = F32B.N.n4.eval (envI s) := rfl
theorem t5 (s : Sh) : N.n5.eval (envA s) = F32B.N.n5.eval (envI s) := rfl
theorem t6 (s : Sh) : N.n6.eval (envA s) = F32B.N.n6.eval (envI s) := rfl
theorem t7 (s : Sh) : N.n7.eval (envA s) = F32B.N.n7.eval (envI s) := rfl
theorem t8 (s : Sh) : N.n8.eval (envA s) = F32B.N.n8.eval (envI s) := rfl
theorem t9 (s : Sh) : N.n9.eval (envA s) = F32B.N.n9.eval (envI s) := rfl
theorem t10 (s : Sh) : N.n10.eval (envA s) = F32B.N.n10.eval (envI s) := rfl
theorem t11 (s : Sh) : N.n11.eval (envA s) = F32B.N.n11.eval (envI s) := rfl
theorem t12 (s : Sh) : N.n12.eval (envA s) = F32B.N.n12.eval (envI s) := rfl
theorem t13 (s : Sh) : N.n13.eval (envA s) = F32B.N.n13.eval (envI s) := rfl
theorem t14 (s : Sh) : N.n14.eval (envA s) = F32B.N.n14.eval (envI s) := rfl
theorem t15 (s : Sh) : N.n15.eval (envA s) = F32B.N.n15.eval (envI s) := rfl
theorem t16 (s : Sh) : N.n16.eval (envA s) = F32B.N.n16.eval (envI s) := rfl
theorem t17 (s : Sh) : N.n17.eval (envA s) = F32B.N.n17.eval (envI s) := rfl
theorem t18 (s : Sh) : N.n18.eval (envA s) = F32B.N.n18.eval (envI s) := rfl
theorem t19 (s : Sh) : N.n19.eval (envA s) = F32B.N.n19.eval (envI s) := rfl
theorem t20 (s : Sh) : N.n20.eval (envA s) = F32B.N.n20.eval (envI s) := rfl
theorem t21 (s : Sh) : N.n21.eval (envA s) = F32B.N.n21.eval (envI s) := rfl
theorem t22 (s : Sh) : N.n22.eval (envA s) = F32B.N.n22.eval (envI s) := rfl
theorem t23 (s : Sh) : N.n23.eval (envA s) = F32B.N.n23.eval (envI s) := rfl
theorem t24 (s : Sh) : N.n24.eval (envA s) = F32B.N.n24.eval (envI s) := rfl
theorem t25 (s : Sh) : N.n25.eval (envA s) = F32B.N.n25.eval (envI s) := rfl
theorem t26 (s : Sh) : N.n26.eval (envA s) = F32B.N.n26.eval (envI s) := rfl
theorem t27 (s : Sh) : N.n27.eval (envA s) = F32B.N.n27.eval (envI s) := rfl
theorem t28 (s : Sh) : N.n28.eval (envA s) = F32B.N.n28.eval (envI s) := rfl
theorem t29 (s : Sh) : N.n29.eval (envA s) = F32B.N.n29.eval (envI s) := rfl
theorem t30 (s : Sh) : N.n30.eval (envA s) = F32B.N.n30.eval (envI s) := rfl
theorem t31 (s : Sh) : N.n31.eval (envA s) = F32B.N.n31.eval (envI s) := rfl
theorem t32 (s : Sh) : N.n32.eval (envA s) = F32B.N.n32.eval (envI s) := rfl
theorem t33 (s : Sh) : N.n33.eval (envA s) = F32B.N.n33.eval (envI s) := rfl
theorem t34 (s : Sh) : N.n34.eval (envA s) = F32B.N.n34.eval (envI s) := rfl
theorem t35 (s : Sh) : N.n35.eval (envA s) = F32B.N.n35.eval (envI s) := rfl
theorem t36 (s : Sh) : N.n36.eval (envA s) = F32B.N.n36.eval (envI s) := rfl
theorem t37 (s : Sh) : N.n37.eval (envA s) = F32B.N.n37.eval (envI s) := rfl
theorem t38 (s : Sh) : N.n38.eval (envA s) = F32B.N.n38.eval (envI s) := rfl
theorem t39 (s : Sh) : N.n39.eval (envA s) = F32B.N.n39.eval (envI s) := rfl
theorem t40 (s : Sh) : N.n40.eval (envA s) = F32B.N.n40.eval (envI s) := rfl
theorem t41 (s : Sh) : N.n41.eval (envA s) = F32B.N.n41.eval (envI s) := rfl
theorem t42 (s : Sh) : N.n42.eval (envA s) = F32B.N.n42.eval (envI s) := rfl
theorem t43 (s : Sh) : N.n43.eval (envA s) = F32B.N.n43.eval (envI s) := rfl
theorem t44 (s : Sh) : N.n44.eval (envA s) = F32B.N.n44.eval (envI s) := rfl
theorem t45 (s : Sh) : N.n45.eval (envA s) = F32B.N.n45.eval (envI s) := rfl
theorem t46 (s : Sh) : N.n46.eval (envA s) = F32B.N.n46.eval (envI s) := rfl
theorem t47 (s : Sh) : N.n47.eval (envA s) = F32B.N.n47.eval (envI s) := rfl
theorem t48 (s : Sh) : N.n48.eval (envA s) = F32B.N.n48.eval (envI s) := rfl
theorem t49 (s : Sh) : N.n49.eval (envA s) = F32B.N.n49.eval (envI s) := rfl
theorem t50 (s : Sh) : N.n50.eval (envA s) = F32B.N.n50.eval (envI s) := rfl
theorem t51 (s : Sh) : N.n51.eval (envA s) = F32B.N.n51.eval (envI s) := rfl
theorem t52 (s : Sh) : N.n52.eval (envA s) = F32B.N.n52.eval (envI s) := rfl
theorem t53 (s : Sh) : N.n53.eval (envA s) = F32B.N.n53.eval (envI s) := rfl
theorem t54 (s : Sh) : N.n54.eval (envA s) = F32B.N.n54.eval (envI s) := rfl
theorem t55 (s : Sh) : N.n55.eval (envA s) = F32B.N.n55.eval (envI s) := rfl
theorem t56 (s : Sh) : N.n56.eval (envA s) = F32B.N.n56.eval (envI s) := rfl
theorem t57 (s : Sh) : N.n57.eval (envA s) = F32B.N.n57.eval (envI s) := rfl
theorem t58 (s : Sh) : N.n58.eval (envA s) = F32B.N.n58.eval (envI s) := rfl
theorem t59 (s : Sh) : N.n59.eval (envA s) = F32B.N.n59.eval (envI s) := rfl
theorem t60 (s : Sh) : N.n60.eval (envA s) = F32B.N.n60.eval (envI s) := rfl
theorem t61 (s : Sh) : N.n61.eval (envA s) = F32B.N.n61.eval (envI s) := rfl
theorem t62 (s : Sh) : N.n62.eval (envA s) = F32B.N.n62.eval (envI s) := rfl
theorem t63 (s : Sh) : N.n63.eval (envA s) = F32B.N.n64.eval (envI s) := rfl
theorem t64 (s : Sh) : N.n64.eval (envA s) = F32B.N.n65.eval (envI s) := rfl
theorem t65 (s : Sh) : N.n65.eval (envA s) = F32B.N.n66.eval (envI s) := rfl
theorem t66 (s : Sh) : N.n66.eval (envA s) = F32B.N.n67.eval (envI s) := rfl
theorem t67 (s : Sh) : N.n67.eval (envA s) = F32B.N.n68.eval (envI s) := rfl
theorem t68 (s : Sh) : N.n68.eval (envA s) = F32B.N.n63.eval (envI s) := rfl
theorem t69 (s : Sh) : N.n69.eval (envA s) = F32B.N.n69.eval (envI s) := rfl
theorem t70 (s : Sh) : N.n70.eval (envA s) = F32B.N.n70.eval (envI s) := rfl
theorem t71 (s : Sh) : N.n71.eval (envA s) = F32B.N.n71.eval (envI s) := rfl
theorem t72 (s : Sh) : N.n72.eval (envA s) = F32B.N.n72.eval (envI s) := rfl
theorem t73 (s : Sh) : N.n73.eval (envA s) = F32B.N.n73.eval (envI s) := rfl
theorem t74 (s : Sh) : N.n74.eval (envA s) = F32B.N.n74.eval (envI s) := rfl
theorem t75 (s : Sh) : N.n75.eval (envA s) = F32B.N.n75.eval (envI s) := rfl
theorem t76 (s : Sh) : N.n76.eval (envA s) = F32B.N.n76.eval (envI s) := rfl
theorem t77 (s : Sh) : N.n77.eval (envA s) = F32B.N.n77.eval (envI s) := rfl
theorem t78 (s : Sh) : N.n78.eval (envA s) = F32B.N.n78.eval (envI s) := rfl
theorem t79 (s : Sh) : N.n79.eval (envA s) = F32B.N.n79.eval (envI s) := rfl
theorem t80 (s : Sh) : N.n80.eval (envA s) = F32B.N.n80.eval (envI s) := rfl
theorem t81 (s : Sh) : N.n81.eval (envA s) = F32B.N.n81.eval (envI s) := rfl
theorem t82 (s : Sh) : N.n82.eval (envA s) = F32B.N.n82.eval (envI s) := rfl
theorem t83 (s : Sh) : N.n83.eval (envA s) = F32B.N.n83.eval (envI s) := rfl
theorem t84 (s : Sh) : N.n84.eval (envA s) = F32B.N.n84.eval (envI s) := rfl
theorem t85 (s : Sh) : N.n85.eval (envA s) = F32B.N.n85.eval (envI s) := rfl
theorem t86 (s : Sh) : N.n86.eval (envA s) = F32B.N.n86.eval (envI s) := rfl
theorem t87 (s : Sh) : N.n87.eval (envA s) = F32B.N.n87.eval (envI s) := rfl
theorem t88 (s : Sh) : N.n88.eval (envA s) = F32B.N.n88.eval (envI s) := rfl
theorem t89 (s : Sh) : N.n89.eval (envA s) = F32B.N.n89.eval (envI s) := rfl
theorem t90 (s : Sh) : N.n90.eval (envA s) = F32B.N.n90.eval (envI s) := rfl
theorem t91 (s : Sh) : N.n91.eval (envA s) = F32B.N.n91.eval (envI s) := rfl

theorem e6 {s : Sh} (h : PreT s) : N.n6.eval (envA s) = some (if s.T ≤ s.t then 1 else 0) :=
  (t6 s).trans (F32B.e6 h)
theorem e45 {s : Sh} (h : PreW (dupA s)) : N.n45.eval (envA s) = some (if s.n < 4 * s.r + 4 then 1 else 0) :=
  (t45 s).trans (F32B.e45 h)
theorem e52 {s : Sh} (h : PreW (dupA s)) : N.n52.eval (envA s) = some (s.A + 16 * s.r) :=
  (t52 s).trans (F32B.e52 h)
theorem e55 {s : Sh} (h : PreW (dupA s)) : N.n55.eval (envA s) = some 0 :=
  (t55 s).trans (F32B.e55 h)
theorem e56 {s : Sh} (h : PreW (dupA s)) : N.n56.eval (envA s) = some (s.P + 16 * s.r) :=
  (t56 s).trans (F32B.e56 h)
theorem e59 {s : Sh} (h : PreW (dupA s)) : N.n59.eval (envA s) = some (s.P + 16 * s.r) :=
  (t59 s).trans (F32B.e59 h)
theorem e60 {s : Sh} (h : PreW (dupA s)) : N.n60.eval (envA s) = some ((s.P + 16 * s.r) + 4) :=
  (t60 s).trans (F32B.e60 h)
theorem e61 {s : Sh} (h : PreW (dupA s)) : N.n61.eval (envA s) = some ((s.P + 16 * s.r) + 8) :=
  (t61 s).trans (F32B.e61 h)
theorem e62 {s : Sh} (h : PreW (dupA s)) : N.n62.eval (envA s) = some ((s.P + 16 * s.r) + 12) :=
  (t62 s).trans (F32B.e62 h)
theorem e68 {s : Sh} (h : PreW (dupA s)) : N.n68.eval (envA s) = some ((s.A + 16 * s.r) + 8) :=
  (t68 s).trans (F32B.e63 h)
theorem e70 {s : Sh} (h : PreW (dupA s)) : N.n70.eval (envA s) = some (if s.n ≤ 4 * s.r then 1 else 0) :=
  (t70 s).trans (F32B.e70 h)
theorem e75 {s : Sh} (h : PreW (dupA s)) : N.n75.eval (envA s) = some (if s.n ≤ 4 * s.r + 1 then 1 else 0) :=
  (t75 s).trans (F32B.e75 h)
theorem e80 {s : Sh} (h : PreW (dupA s)) : N.n80.eval (envA s) = some (if s.n ≤ 4 * s.r + 2 then 1 else 0) :=
  (t80 s).trans (F32B.e80 h)
theorem e86 {s : Sh} (h : PreW (dupA s)) : N.n86.eval (envA s) = some (if s.n ≤ 4 * s.r + 3 then 1 else 0) :=
  (t86 s).trans (F32B.e86 h)
theorem e87 {s : Sh} (h : PreW (dupA s)) : N.n87.eval (envA s) = some ((s.P + 16 * s.r) + 4) :=
  (t87 s).trans (F32B.e87 h)
theorem e88 {s : Sh} (h : PreW (dupA s)) : N.n88.eval (envA s) = some ((s.A + 16 * s.r) + 4) :=
  (t88 s).trans (F32B.e88 h)
theorem e89 {s : Sh} (h : PreW (dupA s)) : N.n89.eval (envA s) = some ((s.P + 16 * s.r) + 8) :=
  (t89 s).trans (F32B.e89 h)
theorem e90 {s : Sh} (h : PreW (dupA s)) : N.n90.eval (envA s) = some ((s.P + 16 * s.r) + 12) :=
  (t90 s).trans (F32B.e90 h)
theorem e91 {s : Sh} (h : PreW (dupA s)) : N.n91.eval (envA s) = some ((s.A + 16 * s.r) + 12) :=
  (t91 s).trans (F32B.e91 h)

theorem e67 {s : Sh} (h : PreT s) (hs0 : 0 ≤ s.sb) (hs1 : s.sb < 2 ^ 31) (hq : s.q * s.sb < 2 ^ 31)
    (hb0 : 0 ≤ s.b) (hend : s.b + 4 * (s.q * s.sb) + 16 * s.W + 64 < 2 ^ 62) :
    N.n67.eval (envA s) = some (bS s) :=
  (t67 s).trans (F32B.e68 h hs0 hs1 hq hb0 hend)

end Sol.F32A
