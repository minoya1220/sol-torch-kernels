import Sol.T16SNodes
import Sol.UsBEval

/-! # Address facts for the 16-bit three-input kernel with all inputs strided

As `UsBBEval.lean` with a third input: each term is a term of the strided 16-bit one-input kernel
(`UsBEval.lean`) with the parameters at other offsets, so the output addresses, guards and first input's
reads evaluate like that kernel's under `(a, sa, ssa)` (`t`, `rfl`), the second input's reads under
`(b, sb, ssb)` (`u`, `rfl`) and the third input's under `(e, se, sse)` (`v`, `rfl`). Element `k` of the
thread's row is read at `a + 2 q sa + 2 (k ssa)`, `b + 2 q sb + 2 (k ssb)` and `e + 2 q se + 2 (k sse)`.
Generated from the node files. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.T16S
open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P PreT PreW qW rFacts)
open Sol.UsB (envIS PreS Sh.AS)

/-- The kernel's integer valuation: the three inputs' pointers, row strides and element steps from the
arguments, the output and launch values from the shape. -/
def envI3 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : Var → Option ℤ
  | .tid => some s.tid
  | .sreg .ctaidX => some s.cx
  | .param 0 .w64 => some a
  | .param 8 .w64 => some b
  | .param 16 .w64 => some e
  | .param 24 .w64 => some s.o
  | .param 32 .w32 => some s.n
  | .param 36 .w32 => some s.W
  | .param 40 .w32 => some s.T
  | .param 48 .w32 => some sa
  | .param 52 .w32 => some sb
  | .param 56 .w32 => some se
  | .param 60 .w32 => some s.so
  | .param 64 .w32 => some ssa
  | .param 68 .w32 => some ssb
  | .param 72 .w32 => some sse
  | _ => none

/-- All three inputs meet the strided one-input kernel's input conditions. -/
def PreS3 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : Prop :=
  PreS s a sa ssa ∧ PreS s b sb ssb ∧ PreS s e se sse

theorem t0 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n0.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n0.eval (envIS s a sa ssa) := rfl
theorem t1 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n1.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n1.eval (envIS s a sa ssa) := rfl
theorem t2 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n2.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n2.eval (envIS s a sa ssa) := rfl
theorem t3 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n3.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n3.eval (envIS s a sa ssa) := rfl
theorem t4 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n4.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n4.eval (envIS s a sa ssa) := rfl
theorem t5 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n5.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n5.eval (envIS s a sa ssa) := rfl
theorem t6 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n6.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n6.eval (envIS s a sa ssa) := rfl
theorem t7 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n7.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n7.eval (envIS s a sa ssa) := rfl
theorem t8 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n8.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n8.eval (envIS s a sa ssa) := rfl
theorem t9 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n9.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n9.eval (envIS s a sa ssa) := rfl
theorem t10 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n10.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n10.eval (envIS s a sa ssa) := rfl
theorem t11 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n11.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n11.eval (envIS s a sa ssa) := rfl
theorem t12 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n12.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n12.eval (envIS s a sa ssa) := rfl
theorem t13 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n13.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n13.eval (envIS s a sa ssa) := rfl
theorem t14 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n14.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n14.eval (envIS s a sa ssa) := rfl
theorem t15 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n15.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n15.eval (envIS s a sa ssa) := rfl
theorem t16 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n16.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n16.eval (envIS s a sa ssa) := rfl
theorem t17 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n17.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n17.eval (envIS s a sa ssa) := rfl
theorem t18 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n18.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n18.eval (envIS s a sa ssa) := rfl
theorem t19 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n19.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n19.eval (envIS s a sa ssa) := rfl
theorem t20 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n20.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n20.eval (envIS s a sa ssa) := rfl
theorem t21 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n21.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n21.eval (envIS s a sa ssa) := rfl
theorem t22 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n22.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n22.eval (envIS s a sa ssa) := rfl
theorem t23 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n23.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n23.eval (envIS s a sa ssa) := rfl
theorem t24 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n24.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n24.eval (envIS s a sa ssa) := rfl
theorem t25 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n25.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n25.eval (envIS s a sa ssa) := rfl
theorem t26 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n26.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n26.eval (envIS s a sa ssa) := rfl
theorem t27 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n27.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n27.eval (envIS s a sa ssa) := rfl
theorem t28 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n28.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n28.eval (envIS s a sa ssa) := rfl
theorem t29 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n29.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n29.eval (envIS s a sa ssa) := rfl
theorem t30 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n30.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n30.eval (envIS s a sa ssa) := rfl
theorem t31 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n31.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n31.eval (envIS s a sa ssa) := rfl
theorem t32 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n32.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n32.eval (envIS s a sa ssa) := rfl
theorem t33 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n33.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n33.eval (envIS s a sa ssa) := rfl
theorem t34 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n34.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n34.eval (envIS s a sa ssa) := rfl
theorem t35 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n35.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n35.eval (envIS s a sa ssa) := rfl
theorem t36 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n36.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n36.eval (envIS s a sa ssa) := rfl
theorem t37 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n37.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n37.eval (envIS s a sa ssa) := rfl
theorem t38 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n38.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n38.eval (envIS s a sa ssa) := rfl
theorem t39 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n39.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n39.eval (envIS s a sa ssa) := rfl
theorem t40 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n40.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n40.eval (envIS s a sa ssa) := rfl
theorem t41 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n41.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n41.eval (envIS s a sa ssa) := rfl
theorem t42 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n42.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n42.eval (envIS s a sa ssa) := rfl
theorem t43 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n43.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n43.eval (envIS s a sa ssa) := rfl
theorem t44 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n44.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n44.eval (envIS s a sa ssa) := rfl
theorem t45 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n45.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n45.eval (envIS s a sa ssa) := rfl
theorem t46 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n46.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n46.eval (envIS s a sa ssa) := rfl
theorem t47 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n47.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n47.eval (envIS s a sa ssa) := rfl
theorem t48 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n48.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n48.eval (envIS s a sa ssa) := rfl
theorem t49 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n49.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n49.eval (envIS s a sa ssa) := rfl
theorem t50 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n50.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n50.eval (envIS s a sa ssa) := rfl
theorem t51 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n51.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n51.eval (envIS s a sa ssa) := rfl
theorem t52 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n52.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n52.eval (envIS s a sa ssa) := rfl
theorem t53 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n53.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n53.eval (envIS s a sa ssa) := rfl
theorem t54 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n54.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n54.eval (envIS s a sa ssa) := rfl
theorem t55 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n55.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n55.eval (envIS s a sa ssa) := rfl
theorem t56 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n56.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n56.eval (envIS s a sa ssa) := rfl
theorem t57 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n57.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n57.eval (envIS s a sa ssa) := rfl
theorem t58 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n58.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n58.eval (envIS s a sa ssa) := rfl
theorem t59 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n59.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n59.eval (envIS s a sa ssa) := rfl
theorem t60 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n60.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n60.eval (envIS s a sa ssa) := rfl
theorem t61 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n61.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n61.eval (envIS s a sa ssa) := rfl
theorem t62 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n62.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n62.eval (envIS s a sa ssa) := rfl
theorem t63 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n63.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n63.eval (envIS s a sa ssa) := rfl
theorem t64 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n64.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n64.eval (envIS s a sa ssa) := rfl
theorem t65 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n65.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n65.eval (envIS s a sa ssa) := rfl
theorem t66 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n66.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n66.eval (envIS s a sa ssa) := rfl
theorem t67 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n67.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n67.eval (envIS s a sa ssa) := rfl
theorem t68 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n68.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n68.eval (envIS s a sa ssa) := rfl
theorem t69 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n69.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n69.eval (envIS s a sa ssa) := rfl
theorem t70 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n70.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n70.eval (envIS s a sa ssa) := rfl
theorem t71 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n71.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n71.eval (envIS s a sa ssa) := rfl
theorem t72 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n72.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n72.eval (envIS s a sa ssa) := rfl
theorem t73 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n73.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n73.eval (envIS s a sa ssa) := rfl
theorem t74 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n74.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n74.eval (envIS s a sa ssa) := rfl
theorem t75 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n75.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n75.eval (envIS s a sa ssa) := rfl
theorem t76 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n76.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n76.eval (envIS s a sa ssa) := rfl
theorem u77 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n77.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n59.eval (envIS s b sb ssb) := rfl
theorem u78 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n78.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n60.eval (envIS s b sb ssb) := rfl
theorem u79 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n79.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n61.eval (envIS s b sb ssb) := rfl
theorem u80 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n80.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n62.eval (envIS s b sb ssb) := rfl
theorem u81 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n81.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n63.eval (envIS s b sb ssb) := rfl
theorem u82 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n82.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n64.eval (envIS s b sb ssb) := rfl
theorem u83 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n83.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n65.eval (envIS s b sb ssb) := rfl
theorem u84 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n84.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n66.eval (envIS s b sb ssb) := rfl
theorem u85 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n85.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n67.eval (envIS s b sb ssb) := rfl
theorem u86 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n86.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n68.eval (envIS s b sb ssb) := rfl
theorem u87 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n87.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n69.eval (envIS s b sb ssb) := rfl
theorem u88 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n88.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n70.eval (envIS s b sb ssb) := rfl
theorem u89 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n89.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n71.eval (envIS s b sb ssb) := rfl
theorem u90 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n90.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n72.eval (envIS s b sb ssb) := rfl
theorem u91 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n91.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n73.eval (envIS s b sb ssb) := rfl
theorem u92 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n92.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n74.eval (envIS s b sb ssb) := rfl
theorem u93 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n93.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n75.eval (envIS s b sb ssb) := rfl
theorem u94 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n94.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n76.eval (envIS s b sb ssb) := rfl
theorem v95 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n95.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n59.eval (envIS s e se sse) := rfl
theorem v96 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n96.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n60.eval (envIS s e se sse) := rfl
theorem v97 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n97.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n61.eval (envIS s e se sse) := rfl
theorem v98 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n98.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n62.eval (envIS s e se sse) := rfl
theorem v99 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n99.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n63.eval (envIS s e se sse) := rfl
theorem v100 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n100.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n64.eval (envIS s e se sse) := rfl
theorem v101 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n101.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n65.eval (envIS s e se sse) := rfl
theorem v102 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n102.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n66.eval (envIS s e se sse) := rfl
theorem v103 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n103.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n67.eval (envIS s e se sse) := rfl
theorem v104 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n104.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n68.eval (envIS s e se sse) := rfl
theorem v105 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n105.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n69.eval (envIS s e se sse) := rfl
theorem v106 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n106.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n70.eval (envIS s e se sse) := rfl
theorem v107 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n107.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n71.eval (envIS s e se sse) := rfl
theorem v108 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n108.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n72.eval (envIS s e se sse) := rfl
theorem v109 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n109.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n73.eval (envIS s e se sse) := rfl
theorem v110 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n110.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n74.eval (envIS s e se sse) := rfl
theorem v111 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n111.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n75.eval (envIS s e se sse) := rfl
theorem v112 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n112.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n76.eval (envIS s e se sse) := rfl
theorem t113 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n113.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n77.eval (envIS s a sa ssa) := rfl
theorem t114 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n114.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n78.eval (envIS s a sa ssa) := rfl
theorem t115 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n115.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n79.eval (envIS s a sa ssa) := rfl
theorem t116 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n116.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n80.eval (envIS s a sa ssa) := rfl
theorem t117 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n117.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n81.eval (envIS s a sa ssa) := rfl
theorem t118 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n118.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n82.eval (envIS s a sa ssa) := rfl
theorem t119 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n119.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n83.eval (envIS s a sa ssa) := rfl
theorem t120 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n120.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n84.eval (envIS s a sa ssa) := rfl
theorem t121 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n121.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n85.eval (envIS s a sa ssa) := rfl
theorem t122 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n122.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n86.eval (envIS s a sa ssa) := rfl
theorem t123 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n123.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n87.eval (envIS s a sa ssa) := rfl
theorem t124 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n124.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n88.eval (envIS s a sa ssa) := rfl
theorem t125 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n125.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n89.eval (envIS s a sa ssa) := rfl
theorem t126 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n126.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n90.eval (envIS s a sa ssa) := rfl
theorem t127 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n127.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n91.eval (envIS s a sa ssa) := rfl
theorem t128 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n128.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n92.eval (envIS s a sa ssa) := rfl
theorem t129 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n129.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n93.eval (envIS s a sa ssa) := rfl
theorem t130 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n130.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n94.eval (envIS s a sa ssa) := rfl
theorem t131 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n131.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n95.eval (envIS s a sa ssa) := rfl
theorem t132 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n132.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n96.eval (envIS s a sa ssa) := rfl
theorem t133 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n133.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n97.eval (envIS s a sa ssa) := rfl
theorem t134 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n134.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n98.eval (envIS s a sa ssa) := rfl
theorem t135 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n135.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n99.eval (envIS s a sa ssa) := rfl
theorem t136 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n136.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n100.eval (envIS s a sa ssa) := rfl
theorem t137 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n137.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n101.eval (envIS s a sa ssa) := rfl
theorem t138 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n138.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n102.eval (envIS s a sa ssa) := rfl
theorem t139 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n139.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n103.eval (envIS s a sa ssa) := rfl
theorem t140 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n140.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n104.eval (envIS s a sa ssa) := rfl
theorem t141 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n141.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n105.eval (envIS s a sa ssa) := rfl
theorem t142 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n142.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n106.eval (envIS s a sa ssa) := rfl
theorem t143 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n143.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n107.eval (envIS s a sa ssa) := rfl
theorem t144 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n144.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n108.eval (envIS s a sa ssa) := rfl
theorem t145 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n145.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n109.eval (envIS s a sa ssa) := rfl
theorem t146 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n146.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n110.eval (envIS s a sa ssa) := rfl
theorem t147 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n147.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n111.eval (envIS s a sa ssa) := rfl
theorem t148 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n148.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n112.eval (envIS s a sa ssa) := rfl
theorem t149 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n149.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n113.eval (envIS s a sa ssa) := rfl
theorem t150 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n150.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n114.eval (envIS s a sa ssa) := rfl
theorem t151 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n151.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n115.eval (envIS s a sa ssa) := rfl
theorem t152 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n152.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n116.eval (envIS s a sa ssa) := rfl
theorem t153 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n153.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n117.eval (envIS s a sa ssa) := rfl
theorem t154 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n154.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n118.eval (envIS s a sa ssa) := rfl
theorem t155 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n155.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n119.eval (envIS s a sa ssa) := rfl
theorem t156 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n156.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n120.eval (envIS s a sa ssa) := rfl
theorem u157 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n157.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n118.eval (envIS s b sb ssb) := rfl
theorem u158 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n158.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n119.eval (envIS s b sb ssb) := rfl
theorem u159 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n159.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n120.eval (envIS s b sb ssb) := rfl
theorem v160 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n160.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n118.eval (envIS s e se sse) := rfl
theorem v161 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n161.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n119.eval (envIS s e se sse) := rfl
theorem v162 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n162.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n120.eval (envIS s e se sse) := rfl
theorem t163 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n163.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n121.eval (envIS s a sa ssa) := rfl
theorem t164 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n164.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n122.eval (envIS s a sa ssa) := rfl
theorem t165 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n165.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n123.eval (envIS s a sa ssa) := rfl
theorem t166 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n166.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n124.eval (envIS s a sa ssa) := rfl
theorem u167 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n167.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n122.eval (envIS s b sb ssb) := rfl
theorem u168 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n168.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n123.eval (envIS s b sb ssb) := rfl
theorem u169 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n169.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n124.eval (envIS s b sb ssb) := rfl
theorem v170 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n170.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n122.eval (envIS s e se sse) := rfl
theorem v171 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n171.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n123.eval (envIS s e se sse) := rfl
theorem v172 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n172.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n124.eval (envIS s e se sse) := rfl
theorem t173 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n173.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n125.eval (envIS s a sa ssa) := rfl
theorem t174 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n174.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n126.eval (envIS s a sa ssa) := rfl
theorem t175 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n175.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n127.eval (envIS s a sa ssa) := rfl
theorem t176 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n176.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n128.eval (envIS s a sa ssa) := rfl
theorem u177 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n177.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n126.eval (envIS s b sb ssb) := rfl
theorem u178 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n178.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n127.eval (envIS s b sb ssb) := rfl
theorem u179 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n179.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n128.eval (envIS s b sb ssb) := rfl
theorem v180 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n180.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n126.eval (envIS s e se sse) := rfl
theorem v181 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n181.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n127.eval (envIS s e se sse) := rfl
theorem v182 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n182.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n128.eval (envIS s e se sse) := rfl
theorem t183 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n183.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n129.eval (envIS s a sa ssa) := rfl
theorem t184 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n184.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n130.eval (envIS s a sa ssa) := rfl
theorem t185 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n185.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n131.eval (envIS s a sa ssa) := rfl
theorem t186 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n186.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n132.eval (envIS s a sa ssa) := rfl
theorem u187 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n187.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n130.eval (envIS s b sb ssb) := rfl
theorem u188 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n188.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n131.eval (envIS s b sb ssb) := rfl
theorem u189 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n189.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n132.eval (envIS s b sb ssb) := rfl
theorem v190 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n190.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n130.eval (envIS s e se sse) := rfl
theorem v191 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n191.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n131.eval (envIS s e se sse) := rfl
theorem v192 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n192.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n132.eval (envIS s e se sse) := rfl
theorem t193 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n193.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n133.eval (envIS s a sa ssa) := rfl
theorem t194 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n194.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n134.eval (envIS s a sa ssa) := rfl
theorem t195 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n195.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n135.eval (envIS s a sa ssa) := rfl
theorem t196 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n196.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n136.eval (envIS s a sa ssa) := rfl
theorem t197 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n197.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n137.eval (envIS s a sa ssa) := rfl
theorem u198 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n198.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n135.eval (envIS s b sb ssb) := rfl
theorem u199 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n199.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n136.eval (envIS s b sb ssb) := rfl
theorem u200 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n200.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n137.eval (envIS s b sb ssb) := rfl
theorem v201 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n201.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n135.eval (envIS s e se sse) := rfl
theorem v202 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n202.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n136.eval (envIS s e se sse) := rfl
theorem v203 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n203.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n137.eval (envIS s e se sse) := rfl
theorem t204 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n204.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n138.eval (envIS s a sa ssa) := rfl
theorem t205 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n205.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n139.eval (envIS s a sa ssa) := rfl
theorem t206 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n206.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n140.eval (envIS s a sa ssa) := rfl
theorem t207 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n207.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n141.eval (envIS s a sa ssa) := rfl
theorem u208 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n208.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n139.eval (envIS s b sb ssb) := rfl
theorem u209 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n209.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n140.eval (envIS s b sb ssb) := rfl
theorem u210 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n210.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n141.eval (envIS s b sb ssb) := rfl
theorem v211 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n211.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n139.eval (envIS s e se sse) := rfl
theorem v212 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n212.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n140.eval (envIS s e se sse) := rfl
theorem v213 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n213.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n141.eval (envIS s e se sse) := rfl
theorem t214 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n214.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n142.eval (envIS s a sa ssa) := rfl
theorem t215 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n215.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n143.eval (envIS s a sa ssa) := rfl
theorem t216 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n216.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n144.eval (envIS s a sa ssa) := rfl
theorem t217 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n217.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n145.eval (envIS s a sa ssa) := rfl
theorem u218 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n218.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n143.eval (envIS s b sb ssb) := rfl
theorem u219 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n219.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n144.eval (envIS s b sb ssb) := rfl
theorem u220 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n220.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n145.eval (envIS s b sb ssb) := rfl
theorem v221 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n221.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n143.eval (envIS s e se sse) := rfl
theorem v222 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n222.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n144.eval (envIS s e se sse) := rfl
theorem v223 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : N.n223.eval (envI3 s a sa ssa b sb ssb e se sse) = UsB.N.n145.eval (envIS s e se sse) := rfl

theorem e6 {s : Sh} (h : PreT s) (a sa ssa b sb ssb e se sse : ℤ) : N.n6.eval (envI3 s a sa ssa b sb ssb e se sse) = some (if s.T ≤ s.t then 1 else 0) :=
  (t6 s a sa ssa b sb ssb e se sse).trans (UsB.e6 h a sa ssa)
theorem e26 {s : Sh} (h : PreT s) (a sa ssa b sb ssb e se sse : ℤ) : N.n26.eval (envI3 s a sa ssa b sb ssb e se sse) = some s.q :=
  (t26 s a sa ssa b sb ssb e se sse).trans (UsB.e26 h a sa ssa)
theorem e41 {s : Sh} (h : PreW s) (a sa ssa b sb ssb e se sse : ℤ) : N.n41.eval (envI3 s a sa ssa b sb ssb e se sse) = some (8 * s.r) :=
  (t41 s a sa ssa b sb ssb e se sse).trans (UsB.e41 h a sa ssa)
theorem e47 {s : Sh} (h : PreW s) (a sa ssa b sb ssb e se sse : ℤ) : N.n47.eval (envI3 s a sa ssa b sb ssb e se sse) = some (if s.n < 8 * s.r + 8 then 1 else 0) :=
  (t47 s a sa ssa b sb ssb e se sse).trans (UsB.e47 h a sa ssa)
theorem e49 {s : Sh} (h : PreW s) (a sa ssa b sb ssb e se sse : ℤ) : N.n49.eval (envI3 s a sa ssa b sb ssb e se sse) = some (s.P + 16 * s.r) :=
  (t49 s a sa ssa b sb ssb e se sse).trans (UsB.e49 h a sa ssa)
theorem e53 {s : Sh} (h : PreW s) (a sa ssa b sb ssb e se sse : ℤ) : N.n53.eval (envI3 s a sa ssa b sb ssb e se sse) = some (s.P + 16 * s.r) :=
  (t53 s a sa ssa b sb ssb e se sse).trans (UsB.e53 h a sa ssa)
theorem e55 {s : Sh} (h : PreW s) (a sa ssa b sb ssb e se sse : ℤ) : N.n55.eval (envI3 s a sa ssa b sb ssb e se sse) = some ((s.P + 16 * s.r) + 4) :=
  (t55 s a sa ssa b sb ssb e se sse).trans (UsB.e55 h a sa ssa)
theorem e56 {s : Sh} (h : PreW s) (a sa ssa b sb ssb e se sse : ℤ) : N.n56.eval (envI3 s a sa ssa b sb ssb e se sse) = some ((s.P + 16 * s.r) + 8) :=
  (t56 s a sa ssa b sb ssb e se sse).trans (UsB.e56 h a sa ssa)
theorem e58 {s : Sh} (h : PreW s) (a sa ssa b sb ssb e se sse : ℤ) : N.n58.eval (envI3 s a sa ssa b sb ssb e se sse) = some ((s.P + 16 * s.r) + 12) :=
  (t58 s a sa ssa b sb ssb e se sse).trans (UsB.e58 h a sa ssa)
theorem e63 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n63.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s a sa) :=
  (t63 s a sa ssa b sb ssb e se sse).trans (UsB.e63 h hs.1)
theorem e65 {s : Sh} {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n65.eval (envI3 s a sa ssa b sb ssb e se sse) = some ssa :=
  (t65 s a sa ssa b sb ssb e se sse).trans (UsB.e65 hs.1)
theorem e68 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n68.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s a sa + 2 * ((8 * s.r) * ssa)) :=
  (t68 s a sa ssa b sb ssb e se sse).trans (UsB.e68 h hs.1)
theorem e69 {s : Sh} {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n69.eval (envI3 s a sa ssa b sb ssb e se sse) = some (ssa * 2) :=
  (t69 s a sa ssa b sb ssb e se sse).trans (UsB.e69 hs.1)
theorem e70 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n70.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s a sa + 2 * ((8 * s.r + 1) * ssa)) :=
  (t70 s a sa ssa b sb ssb e se sse).trans (UsB.e70 h hs.1)
theorem e71 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n71.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s a sa + 2 * ((8 * s.r + 2) * ssa)) :=
  (t71 s a sa ssa b sb ssb e se sse).trans (UsB.e71 h hs.1)
theorem e72 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n72.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s a sa + 2 * ((8 * s.r + 3) * ssa)) :=
  (t72 s a sa ssa b sb ssb e se sse).trans (UsB.e72 h hs.1)
theorem e73 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n73.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s a sa + 2 * ((8 * s.r + 4) * ssa)) :=
  (t73 s a sa ssa b sb ssb e se sse).trans (UsB.e73 h hs.1)
theorem e74 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n74.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s a sa + 2 * ((8 * s.r + 5) * ssa)) :=
  (t74 s a sa ssa b sb ssb e se sse).trans (UsB.e74 h hs.1)
theorem e75 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n75.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s a sa + 2 * ((8 * s.r + 6) * ssa)) :=
  (t75 s a sa ssa b sb ssb e se sse).trans (UsB.e75 h hs.1)
theorem e76 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n76.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s a sa + 2 * ((8 * s.r + 7) * ssa)) :=
  (t76 s a sa ssa b sb ssb e se sse).trans (UsB.e76 h hs.1)
theorem e81 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n81.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s b sb) :=
  (u81 s a sa ssa b sb ssb e se sse).trans (UsB.e63 h hs.2.1)
theorem e83 {s : Sh} {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n83.eval (envI3 s a sa ssa b sb ssb e se sse) = some ssb :=
  (u83 s a sa ssa b sb ssb e se sse).trans (UsB.e65 hs.2.1)
theorem e86 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n86.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s b sb + 2 * ((8 * s.r) * ssb)) :=
  (u86 s a sa ssa b sb ssb e se sse).trans (UsB.e68 h hs.2.1)
theorem e87 {s : Sh} {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n87.eval (envI3 s a sa ssa b sb ssb e se sse) = some (ssb * 2) :=
  (u87 s a sa ssa b sb ssb e se sse).trans (UsB.e69 hs.2.1)
theorem e88 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n88.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s b sb + 2 * ((8 * s.r + 1) * ssb)) :=
  (u88 s a sa ssa b sb ssb e se sse).trans (UsB.e70 h hs.2.1)
theorem e89 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n89.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s b sb + 2 * ((8 * s.r + 2) * ssb)) :=
  (u89 s a sa ssa b sb ssb e se sse).trans (UsB.e71 h hs.2.1)
theorem e90 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n90.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s b sb + 2 * ((8 * s.r + 3) * ssb)) :=
  (u90 s a sa ssa b sb ssb e se sse).trans (UsB.e72 h hs.2.1)
theorem e91 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n91.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s b sb + 2 * ((8 * s.r + 4) * ssb)) :=
  (u91 s a sa ssa b sb ssb e se sse).trans (UsB.e73 h hs.2.1)
theorem e92 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n92.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s b sb + 2 * ((8 * s.r + 5) * ssb)) :=
  (u92 s a sa ssa b sb ssb e se sse).trans (UsB.e74 h hs.2.1)
theorem e93 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n93.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s b sb + 2 * ((8 * s.r + 6) * ssb)) :=
  (u93 s a sa ssa b sb ssb e se sse).trans (UsB.e75 h hs.2.1)
theorem e94 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n94.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s b sb + 2 * ((8 * s.r + 7) * ssb)) :=
  (u94 s a sa ssa b sb ssb e se sse).trans (UsB.e76 h hs.2.1)
theorem e99 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n99.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s e se) :=
  (v99 s a sa ssa b sb ssb e se sse).trans (UsB.e63 h hs.2.2)
theorem e101 {s : Sh} {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n101.eval (envI3 s a sa ssa b sb ssb e se sse) = some sse :=
  (v101 s a sa ssa b sb ssb e se sse).trans (UsB.e65 hs.2.2)
theorem e104 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n104.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s e se + 2 * ((8 * s.r) * sse)) :=
  (v104 s a sa ssa b sb ssb e se sse).trans (UsB.e68 h hs.2.2)
theorem e105 {s : Sh} {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n105.eval (envI3 s a sa ssa b sb ssb e se sse) = some (sse * 2) :=
  (v105 s a sa ssa b sb ssb e se sse).trans (UsB.e69 hs.2.2)
theorem e106 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n106.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s e se + 2 * ((8 * s.r + 1) * sse)) :=
  (v106 s a sa ssa b sb ssb e se sse).trans (UsB.e70 h hs.2.2)
theorem e107 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n107.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s e se + 2 * ((8 * s.r + 2) * sse)) :=
  (v107 s a sa ssa b sb ssb e se sse).trans (UsB.e71 h hs.2.2)
theorem e108 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n108.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s e se + 2 * ((8 * s.r + 3) * sse)) :=
  (v108 s a sa ssa b sb ssb e se sse).trans (UsB.e72 h hs.2.2)
theorem e109 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n109.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s e se + 2 * ((8 * s.r + 4) * sse)) :=
  (v109 s a sa ssa b sb ssb e se sse).trans (UsB.e73 h hs.2.2)
theorem e110 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n110.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s e se + 2 * ((8 * s.r + 5) * sse)) :=
  (v110 s a sa ssa b sb ssb e se sse).trans (UsB.e74 h hs.2.2)
theorem e111 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n111.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s e se + 2 * ((8 * s.r + 6) * sse)) :=
  (v111 s a sa ssa b sb ssb e se sse).trans (UsB.e75 h hs.2.2)
theorem e112 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n112.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s e se + 2 * ((8 * s.r + 7) * sse)) :=
  (v112 s a sa ssa b sb ssb e se sse).trans (UsB.e76 h hs.2.2)
theorem e114 {s : Sh} (h : PreW s) (a sa ssa b sb ssb e se sse : ℤ) : N.n114.eval (envI3 s a sa ssa b sb ssb e se sse) = some (if s.n ≤ 8 * s.r then 1 else 0) :=
  (t114 s a sa ssa b sb ssb e se sse).trans (UsB.e78 h a sa ssa)
theorem e119 {s : Sh} (h : PreW s) (a sa ssa b sb ssb e se sse : ℤ) : N.n119.eval (envI3 s a sa ssa b sb ssb e se sse) = some (if s.n ≤ 8 * s.r + 1 then 1 else 0) :=
  (t119 s a sa ssa b sb ssb e se sse).trans (UsB.e83 h a sa ssa)
theorem e124 {s : Sh} (h : PreW s) (a sa ssa b sb ssb e se sse : ℤ) : N.n124.eval (envI3 s a sa ssa b sb ssb e se sse) = some (if s.n ≤ 8 * s.r + 2 then 1 else 0) :=
  (t124 s a sa ssa b sb ssb e se sse).trans (UsB.e88 h a sa ssa)
theorem e129 {s : Sh} (h : PreW s) (a sa ssa b sb ssb e se sse : ℤ) : N.n129.eval (envI3 s a sa ssa b sb ssb e se sse) = some (if s.n ≤ 8 * s.r + 3 then 1 else 0) :=
  (t129 s a sa ssa b sb ssb e se sse).trans (UsB.e93 h a sa ssa)
theorem e134 {s : Sh} (h : PreW s) (a sa ssa b sb ssb e se sse : ℤ) : N.n134.eval (envI3 s a sa ssa b sb ssb e se sse) = some (if s.n ≤ 8 * s.r + 4 then 1 else 0) :=
  (t134 s a sa ssa b sb ssb e se sse).trans (UsB.e98 h a sa ssa)
theorem e140 {s : Sh} (h : PreW s) (a sa ssa b sb ssb e se sse : ℤ) : N.n140.eval (envI3 s a sa ssa b sb ssb e se sse) = some (if s.n ≤ 8 * s.r + 5 then 1 else 0) :=
  (t140 s a sa ssa b sb ssb e se sse).trans (UsB.e104 h a sa ssa)
theorem e146 {s : Sh} (h : PreW s) (a sa ssa b sb ssb e se sse : ℤ) : N.n146.eval (envI3 s a sa ssa b sb ssb e se sse) = some (if s.n ≤ 8 * s.r + 6 then 1 else 0) :=
  (t146 s a sa ssa b sb ssb e se sse).trans (UsB.e110 h a sa ssa)
theorem e152 {s : Sh} (h : PreW s) (a sa ssa b sb ssb e se sse : ℤ) : N.n152.eval (envI3 s a sa ssa b sb ssb e se sse) = some (if s.n ≤ 8 * s.r + 7 then 1 else 0) :=
  (t152 s a sa ssa b sb ssb e se sse).trans (UsB.e116 h a sa ssa)
theorem e153 {s : Sh} (h : PreW s) (a sa ssa b sb ssb e se sse : ℤ) : N.n153.eval (envI3 s a sa ssa b sb ssb e se sse) = some ((s.P + 16 * s.r) + 2) :=
  (t153 s a sa ssa b sb ssb e se sse).trans (UsB.e117 h a sa ssa)
theorem e156 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n156.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s a sa + 2 * ((8 * s.r + 1) * ssa)) :=
  (t156 s a sa ssa b sb ssb e se sse).trans (UsB.e120 h hs.1)
theorem e159 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n159.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s b sb + 2 * ((8 * s.r + 1) * ssb)) :=
  (u159 s a sa ssa b sb ssb e se sse).trans (UsB.e120 h hs.2.1)
theorem e162 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n162.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s e se + 2 * ((8 * s.r + 1) * sse)) :=
  (v162 s a sa ssa b sb ssb e se sse).trans (UsB.e120 h hs.2.2)
theorem e163 {s : Sh} (h : PreW s) (a sa ssa b sb ssb e se sse : ℤ) : N.n163.eval (envI3 s a sa ssa b sb ssb e se sse) = some ((s.P + 16 * s.r) + 4) :=
  (t163 s a sa ssa b sb ssb e se sse).trans (UsB.e121 h a sa ssa)
theorem e166 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n166.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s a sa + 2 * ((8 * s.r + 2) * ssa)) :=
  (t166 s a sa ssa b sb ssb e se sse).trans (UsB.e124 h hs.1)
theorem e169 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n169.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s b sb + 2 * ((8 * s.r + 2) * ssb)) :=
  (u169 s a sa ssa b sb ssb e se sse).trans (UsB.e124 h hs.2.1)
theorem e172 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n172.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s e se + 2 * ((8 * s.r + 2) * sse)) :=
  (v172 s a sa ssa b sb ssb e se sse).trans (UsB.e124 h hs.2.2)
theorem e173 {s : Sh} (h : PreW s) (a sa ssa b sb ssb e se sse : ℤ) : N.n173.eval (envI3 s a sa ssa b sb ssb e se sse) = some ((s.P + 16 * s.r) + 6) :=
  (t173 s a sa ssa b sb ssb e se sse).trans (UsB.e125 h a sa ssa)
theorem e176 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n176.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s a sa + 2 * ((8 * s.r + 3) * ssa)) :=
  (t176 s a sa ssa b sb ssb e se sse).trans (UsB.e128 h hs.1)
theorem e179 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n179.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s b sb + 2 * ((8 * s.r + 3) * ssb)) :=
  (u179 s a sa ssa b sb ssb e se sse).trans (UsB.e128 h hs.2.1)
theorem e182 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n182.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s e se + 2 * ((8 * s.r + 3) * sse)) :=
  (v182 s a sa ssa b sb ssb e se sse).trans (UsB.e128 h hs.2.2)
theorem e183 {s : Sh} (h : PreW s) (a sa ssa b sb ssb e se sse : ℤ) : N.n183.eval (envI3 s a sa ssa b sb ssb e se sse) = some ((s.P + 16 * s.r) + 8) :=
  (t183 s a sa ssa b sb ssb e se sse).trans (UsB.e129 h a sa ssa)
theorem e186 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n186.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s a sa + 2 * ((8 * s.r + 4) * ssa)) :=
  (t186 s a sa ssa b sb ssb e se sse).trans (UsB.e132 h hs.1)
theorem e189 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n189.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s b sb + 2 * ((8 * s.r + 4) * ssb)) :=
  (u189 s a sa ssa b sb ssb e se sse).trans (UsB.e132 h hs.2.1)
theorem e192 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n192.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s e se + 2 * ((8 * s.r + 4) * sse)) :=
  (v192 s a sa ssa b sb ssb e se sse).trans (UsB.e132 h hs.2.2)
theorem e194 {s : Sh} (h : PreW s) (a sa ssa b sb ssb e se sse : ℤ) : N.n194.eval (envI3 s a sa ssa b sb ssb e se sse) = some ((s.P + 16 * s.r) + 10) :=
  (t194 s a sa ssa b sb ssb e se sse).trans (UsB.e134 h a sa ssa)
theorem e197 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n197.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s a sa + 2 * ((8 * s.r + 5) * ssa)) :=
  (t197 s a sa ssa b sb ssb e se sse).trans (UsB.e137 h hs.1)
theorem e200 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n200.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s b sb + 2 * ((8 * s.r + 5) * ssb)) :=
  (u200 s a sa ssa b sb ssb e se sse).trans (UsB.e137 h hs.2.1)
theorem e203 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n203.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s e se + 2 * ((8 * s.r + 5) * sse)) :=
  (v203 s a sa ssa b sb ssb e se sse).trans (UsB.e137 h hs.2.2)
theorem e204 {s : Sh} (h : PreW s) (a sa ssa b sb ssb e se sse : ℤ) : N.n204.eval (envI3 s a sa ssa b sb ssb e se sse) = some ((s.P + 16 * s.r) + 12) :=
  (t204 s a sa ssa b sb ssb e se sse).trans (UsB.e138 h a sa ssa)
theorem e207 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n207.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s a sa + 2 * ((8 * s.r + 6) * ssa)) :=
  (t207 s a sa ssa b sb ssb e se sse).trans (UsB.e141 h hs.1)
theorem e210 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n210.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s b sb + 2 * ((8 * s.r + 6) * ssb)) :=
  (u210 s a sa ssa b sb ssb e se sse).trans (UsB.e141 h hs.2.1)
theorem e213 {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} (hs : PreS3 s a sa ssa b sb ssb e se sse) :
    N.n213.eval (envI3 s a sa ssa b sb ssb e se sse) = some (Sh.AS s e se + 2 * ((8 * s.r + 6) * sse)) :=
  (v213 s a sa ssa b sb ssb e se sse).trans (UsB.e141 h hs.2.2)

end Sol.T16S
