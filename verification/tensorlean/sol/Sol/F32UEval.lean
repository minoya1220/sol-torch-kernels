import Sol.F32UNodes
import Sol.F32Eval

/-! # Address facts for the fp32 one-input kernel, from the two-input kernel's

The one-input kernel computes its addresses with the same instructions as the two-input kernel, on its
own parameter offsets. Each of its address and guard terms, valued at its offsets, evaluates exactly
like the two-input kernel's term for the same quantity, by unfolding (`rfl`), so the two-input
kernel's lemmas carry over. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.F32U
open Sol.F32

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

/-! Each term evaluates like the two-input kernel's term for the same quantity. -/
theorem t0 (s : Sh) : N.n0.eval (envIU s) = F32.N.n0.eval (envI s) := rfl
theorem t1 (s : Sh) : N.n1.eval (envIU s) = F32.N.n1.eval (envI s) := rfl
theorem t2 (s : Sh) : N.n2.eval (envIU s) = F32.N.n2.eval (envI s) := rfl
theorem t3 (s : Sh) : N.n3.eval (envIU s) = F32.N.n3.eval (envI s) := rfl
theorem t4 (s : Sh) : N.n4.eval (envIU s) = F32.N.n4.eval (envI s) := rfl
theorem t5 (s : Sh) : N.n5.eval (envIU s) = F32.N.n5.eval (envI s) := rfl
theorem t6 (s : Sh) : N.n6.eval (envIU s) = F32.N.n6.eval (envI s) := rfl
theorem t7 (s : Sh) : N.n7.eval (envIU s) = F32.N.n7.eval (envI s) := rfl
theorem t8 (s : Sh) : N.n8.eval (envIU s) = F32.N.n8.eval (envI s) := rfl
theorem t9 (s : Sh) : N.n9.eval (envIU s) = F32.N.n9.eval (envI s) := rfl
theorem t10 (s : Sh) : N.n10.eval (envIU s) = F32.N.n10.eval (envI s) := rfl
theorem t11 (s : Sh) : N.n11.eval (envIU s) = F32.N.n11.eval (envI s) := rfl
theorem t12 (s : Sh) : N.n12.eval (envIU s) = F32.N.n12.eval (envI s) := rfl
theorem t13 (s : Sh) : N.n13.eval (envIU s) = F32.N.n13.eval (envI s) := rfl
theorem t14 (s : Sh) : N.n14.eval (envIU s) = F32.N.n14.eval (envI s) := rfl
theorem t15 (s : Sh) : N.n15.eval (envIU s) = F32.N.n15.eval (envI s) := rfl
theorem t16 (s : Sh) : N.n16.eval (envIU s) = F32.N.n16.eval (envI s) := rfl
theorem t17 (s : Sh) : N.n17.eval (envIU s) = F32.N.n17.eval (envI s) := rfl
theorem t18 (s : Sh) : N.n18.eval (envIU s) = F32.N.n18.eval (envI s) := rfl
theorem t19 (s : Sh) : N.n19.eval (envIU s) = F32.N.n19.eval (envI s) := rfl
theorem t20 (s : Sh) : N.n20.eval (envIU s) = F32.N.n20.eval (envI s) := rfl
theorem t21 (s : Sh) : N.n21.eval (envIU s) = F32.N.n21.eval (envI s) := rfl
theorem t22 (s : Sh) : N.n22.eval (envIU s) = F32.N.n22.eval (envI s) := rfl
theorem t23 (s : Sh) : N.n23.eval (envIU s) = F32.N.n23.eval (envI s) := rfl
theorem t24 (s : Sh) : N.n24.eval (envIU s) = F32.N.n24.eval (envI s) := rfl
theorem t25 (s : Sh) : N.n25.eval (envIU s) = F32.N.n25.eval (envI s) := rfl
theorem t26 (s : Sh) : N.n26.eval (envIU s) = F32.N.n26.eval (envI s) := rfl
theorem t27 (s : Sh) : N.n27.eval (envIU s) = F32.N.n27.eval (envI s) := rfl
theorem t28 (s : Sh) : N.n28.eval (envIU s) = F32.N.n28.eval (envI s) := rfl
theorem t29 (s : Sh) : N.n29.eval (envIU s) = F32.N.n29.eval (envI s) := rfl
theorem t30 (s : Sh) : N.n30.eval (envIU s) = F32.N.n30.eval (envI s) := rfl
theorem t31 (s : Sh) : N.n31.eval (envIU s) = F32.N.n31.eval (envI s) := rfl
theorem t32 (s : Sh) : N.n32.eval (envIU s) = F32.N.n32.eval (envI s) := rfl
theorem t33 (s : Sh) : N.n33.eval (envIU s) = F32.N.n33.eval (envI s) := rfl
theorem t34 (s : Sh) : N.n34.eval (envIU s) = F32.N.n34.eval (envI s) := rfl
theorem t35 (s : Sh) : N.n35.eval (envIU s) = F32.N.n35.eval (envI s) := rfl
theorem t36 (s : Sh) : N.n36.eval (envIU s) = F32.N.n36.eval (envI s) := rfl
theorem t37 (s : Sh) : N.n37.eval (envIU s) = F32.N.n37.eval (envI s) := rfl
theorem t38 (s : Sh) : N.n38.eval (envIU s) = F32.N.n38.eval (envI s) := rfl
theorem t39 (s : Sh) : N.n39.eval (envIU s) = F32.N.n39.eval (envI s) := rfl
theorem t40 (s : Sh) : N.n40.eval (envIU s) = F32.N.n40.eval (envI s) := rfl
theorem t41 (s : Sh) : N.n41.eval (envIU s) = F32.N.n41.eval (envI s) := rfl
theorem t42 (s : Sh) : N.n42.eval (envIU s) = F32.N.n42.eval (envI s) := rfl
theorem t43 (s : Sh) : N.n43.eval (envIU s) = F32.N.n43.eval (envI s) := rfl
theorem t44 (s : Sh) : N.n44.eval (envIU s) = F32.N.n44.eval (envI s) := rfl
theorem t45 (s : Sh) : N.n45.eval (envIU s) = F32.N.n45.eval (envI s) := rfl
theorem t46 (s : Sh) : N.n46.eval (envIU s) = F32.N.n46.eval (envI s) := rfl
theorem t47 (s : Sh) : N.n47.eval (envIU s) = F32.N.n47.eval (envI s) := rfl
theorem t48 (s : Sh) : N.n48.eval (envIU s) = F32.N.n48.eval (envI s) := rfl
theorem t49 (s : Sh) : N.n49.eval (envIU s) = F32.N.n49.eval (envI s) := rfl
theorem t50 (s : Sh) : N.n50.eval (envIU s) = F32.N.n50.eval (envI s) := rfl
theorem t51 (s : Sh) : N.n51.eval (envIU s) = F32.N.n51.eval (envI s) := rfl
theorem t52 (s : Sh) : N.n52.eval (envIU s) = F32.N.n52.eval (envI s) := rfl
theorem t53 (s : Sh) : N.n53.eval (envIU s) = F32.N.n53.eval (envI s) := rfl
theorem t54 (s : Sh) : N.n54.eval (envIU s) = F32.N.n54.eval (envI s) := rfl
theorem t55 (s : Sh) : N.n55.eval (envIU s) = F32.N.n55.eval (envI s) := rfl
theorem t56 (s : Sh) : N.n56.eval (envIU s) = F32.N.n64.eval (envI s) := rfl
theorem t57 (s : Sh) : N.n57.eval (envIU s) = F32.N.n65.eval (envI s) := rfl
theorem t58 (s : Sh) : N.n58.eval (envIU s) = F32.N.n66.eval (envI s) := rfl
theorem t59 (s : Sh) : N.n59.eval (envIU s) = F32.N.n67.eval (envI s) := rfl
theorem t60 (s : Sh) : N.n60.eval (envIU s) = F32.N.n68.eval (envI s) := rfl
theorem t61 (s : Sh) : N.n61.eval (envIU s) = F32.N.n69.eval (envI s) := rfl
theorem t62 (s : Sh) : N.n62.eval (envIU s) = F32.N.n70.eval (envI s) := rfl
theorem t63 (s : Sh) : N.n63.eval (envIU s) = F32.N.n71.eval (envI s) := rfl
theorem t64 (s : Sh) : N.n64.eval (envIU s) = F32.N.n73.eval (envI s) := rfl
theorem t65 (s : Sh) : N.n65.eval (envIU s) = F32.N.n74.eval (envI s) := rfl
theorem t66 (s : Sh) : N.n66.eval (envIU s) = F32.N.n75.eval (envI s) := rfl
theorem t67 (s : Sh) : N.n67.eval (envIU s) = F32.N.n76.eval (envI s) := rfl
theorem t68 (s : Sh) : N.n68.eval (envIU s) = F32.N.n77.eval (envI s) := rfl
theorem t69 (s : Sh) : N.n69.eval (envIU s) = F32.N.n78.eval (envI s) := rfl
theorem t70 (s : Sh) : N.n70.eval (envIU s) = F32.N.n79.eval (envI s) := rfl
theorem t71 (s : Sh) : N.n71.eval (envIU s) = F32.N.n80.eval (envI s) := rfl
theorem t72 (s : Sh) : N.n72.eval (envIU s) = F32.N.n81.eval (envI s) := rfl
theorem t73 (s : Sh) : N.n73.eval (envIU s) = F32.N.n82.eval (envI s) := rfl
theorem t74 (s : Sh) : N.n74.eval (envIU s) = F32.N.n83.eval (envI s) := rfl
theorem t75 (s : Sh) : N.n75.eval (envIU s) = F32.N.n84.eval (envI s) := rfl
theorem t76 (s : Sh) : N.n76.eval (envIU s) = F32.N.n85.eval (envI s) := rfl
theorem t77 (s : Sh) : N.n77.eval (envIU s) = F32.N.n86.eval (envI s) := rfl
theorem t78 (s : Sh) : N.n78.eval (envIU s) = F32.N.n87.eval (envI s) := rfl
theorem t79 (s : Sh) : N.n79.eval (envIU s) = F32.N.n88.eval (envI s) := rfl
theorem t80 (s : Sh) : N.n80.eval (envIU s) = F32.N.n89.eval (envI s) := rfl
theorem t81 (s : Sh) : N.n81.eval (envIU s) = F32.N.n90.eval (envI s) := rfl
theorem t82 (s : Sh) : N.n82.eval (envIU s) = F32.N.n91.eval (envI s) := rfl
theorem t83 (s : Sh) : N.n83.eval (envIU s) = F32.N.n92.eval (envI s) := rfl
theorem t84 (s : Sh) : N.n84.eval (envIU s) = F32.N.n94.eval (envI s) := rfl
theorem t85 (s : Sh) : N.n85.eval (envIU s) = F32.N.n95.eval (envI s) := rfl
theorem t86 (s : Sh) : N.n86.eval (envIU s) = F32.N.n96.eval (envI s) := rfl

/-! The two-input kernel's evaluation lemmas, carried over. -/
theorem e2 {s : Sh} (h : PreT s) : N.n2.eval (envIU s) = some (256 * s.cx) :=
  (t2 s).trans (F32.e2 h)
theorem e4 {s : Sh} (h : PreT s) : N.n4.eval (envIU s) = some s.t :=
  (t4 s).trans (F32.e4 h)
theorem e6 {s : Sh} (h : PreT s) : N.n6.eval (envIU s) = some (if s.T ≤ s.t then 1 else 0) :=
  (t6 s).trans (F32.e6 h)
theorem e45 {s : Sh} (h : PreW s) : N.n45.eval (envIU s) = some (if s.n < 4 * s.r + 4 then 1 else 0) :=
  (t45 s).trans (F32.e45 h)
theorem e52 {s : Sh} (h : PreW s) : N.n52.eval (envIU s) = some (s.A + 16 * s.r) :=
  (t52 s).trans (F32.e52 h)
theorem e55 {s : Sh} (h : PreW s) : N.n55.eval (envIU s) = some 0 :=
  (t55 s).trans (F32.e55 h)
theorem e56 {s : Sh} (h : PreW s) : N.n56.eval (envIU s) = some (s.P + 16 * s.r) :=
  (t56 s).trans (F32.e64 h)
theorem e59 {s : Sh} (h : PreW s) : N.n59.eval (envIU s) = some (s.P + 16 * s.r) :=
  (t59 s).trans (F32.e67 h)
theorem e60 {s : Sh} (h : PreW s) : N.n60.eval (envIU s) = some ((s.P + 16 * s.r) + 4) :=
  (t60 s).trans (F32.e68 h)
theorem e61 {s : Sh} (h : PreW s) : N.n61.eval (envIU s) = some ((s.P + 16 * s.r) + 8) :=
  (t61 s).trans (F32.e69 h)
theorem e62 {s : Sh} (h : PreW s) : N.n62.eval (envIU s) = some ((s.P + 16 * s.r) + 12) :=
  (t62 s).trans (F32.e70 h)
theorem e63 {s : Sh} (h : PreW s) : N.n63.eval (envIU s) = some ((s.A + 16 * s.r) + 8) :=
  (t63 s).trans (F32.e71 h)
theorem e65 {s : Sh} (h : PreW s) : N.n65.eval (envIU s) = some (if s.n ≤ 4 * s.r then 1 else 0) :=
  (t65 s).trans (F32.e74 h)
theorem e70 {s : Sh} (h : PreW s) : N.n70.eval (envIU s) = some (if s.n ≤ 4 * s.r + 1 then 1 else 0) :=
  (t70 s).trans (F32.e79 h)
theorem e75 {s : Sh} (h : PreW s) : N.n75.eval (envIU s) = some (if s.n ≤ 4 * s.r + 2 then 1 else 0) :=
  (t75 s).trans (F32.e84 h)
theorem e81 {s : Sh} (h : PreW s) : N.n81.eval (envIU s) = some (if s.n ≤ 4 * s.r + 3 then 1 else 0) :=
  (t81 s).trans (F32.e90 h)
theorem e82 {s : Sh} (h : PreW s) : N.n82.eval (envIU s) = some ((s.P + 16 * s.r) + 4) :=
  (t82 s).trans (F32.e91 h)
theorem e83 {s : Sh} (h : PreW s) : N.n83.eval (envIU s) = some ((s.A + 16 * s.r) + 4) :=
  (t83 s).trans (F32.e92 h)
theorem e84 {s : Sh} (h : PreW s) : N.n84.eval (envIU s) = some ((s.P + 16 * s.r) + 8) :=
  (t84 s).trans (F32.e94 h)
theorem e85 {s : Sh} (h : PreW s) : N.n85.eval (envIU s) = some ((s.P + 16 * s.r) + 12) :=
  (t85 s).trans (F32.e95 h)
theorem e86 {s : Sh} (h : PreW s) : N.n86.eval (envIU s) = some ((s.A + 16 * s.r) + 12) :=
  (t86 s).trans (F32.e96 h)

end Sol.F32U
