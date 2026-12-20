import Sol.UsBBNodes
import Sol.UsBEval

/-! # Address facts for the 16-bit two-input kernel with both inputs strided

As `F32SSEval.lean` for 16-bit elements: each term is a term of the strided 16-bit one-input kernel
(`UsBEval.lean`) with the parameters at other offsets, so the output addresses, guards and first input's
reads evaluate like that kernel's under `(a, sa, ssa)` (`t`, `rfl`) and the second input's reads under
`(b, sb, ssb)` (`u`, `rfl`). Element `k` of the thread's row is read at `a + 2 q sa + 2 (k ssa)` and
`b + 2 q sb + 2 (k ssb)`. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.UsBB
open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P PreT PreW qW rFacts)
open Sol.UsB (envIS PreS Sh.AS)

/-- The kernel's integer valuation: both inputs' pointers, row strides and element steps from the
arguments, the output and launch values from the shape. -/
def envIBB (s : Sh) (a sa ssa b sb ssb : ℤ) : Var → Option ℤ
  | .tid => some s.tid
  | .sreg .ctaidX => some s.cx
  | .param 0 .w64 => some a
  | .param 8 .w64 => some b
  | .param 16 .w64 => some s.o
  | .param 24 .w32 => some s.n
  | .param 28 .w32 => some s.W
  | .param 32 .w32 => some s.T
  | .param 40 .w32 => some sa
  | .param 44 .w32 => some sb
  | .param 48 .w32 => some s.so
  | .param 52 .w32 => some ssa
  | .param 56 .w32 => some ssb
  | _ => none

/-- Both inputs meet the strided one-input kernel's input conditions. -/
def PreSS (s : Sh) (a sa ssa b sb ssb : ℤ) : Prop := PreS s a sa ssa ∧ PreS s b sb ssb

theorem t0 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n0.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n0.eval (envIS s a sa ssa) := rfl
theorem t1 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n1.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n1.eval (envIS s a sa ssa) := rfl
theorem t2 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n2.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n2.eval (envIS s a sa ssa) := rfl
theorem t3 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n3.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n3.eval (envIS s a sa ssa) := rfl
theorem t4 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n4.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n4.eval (envIS s a sa ssa) := rfl
theorem t5 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n5.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n5.eval (envIS s a sa ssa) := rfl
theorem t6 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n6.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n6.eval (envIS s a sa ssa) := rfl
theorem t7 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n7.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n7.eval (envIS s a sa ssa) := rfl
theorem t8 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n8.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n8.eval (envIS s a sa ssa) := rfl
theorem t9 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n9.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n9.eval (envIS s a sa ssa) := rfl
theorem t10 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n10.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n10.eval (envIS s a sa ssa) := rfl
theorem t11 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n11.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n11.eval (envIS s a sa ssa) := rfl
theorem t12 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n12.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n12.eval (envIS s a sa ssa) := rfl
theorem t13 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n13.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n13.eval (envIS s a sa ssa) := rfl
theorem t14 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n14.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n14.eval (envIS s a sa ssa) := rfl
theorem t15 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n15.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n15.eval (envIS s a sa ssa) := rfl
theorem t16 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n16.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n16.eval (envIS s a sa ssa) := rfl
theorem t17 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n17.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n17.eval (envIS s a sa ssa) := rfl
theorem t18 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n18.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n18.eval (envIS s a sa ssa) := rfl
theorem t19 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n19.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n19.eval (envIS s a sa ssa) := rfl
theorem t20 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n20.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n20.eval (envIS s a sa ssa) := rfl
theorem t21 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n21.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n21.eval (envIS s a sa ssa) := rfl
theorem t22 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n22.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n22.eval (envIS s a sa ssa) := rfl
theorem t23 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n23.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n23.eval (envIS s a sa ssa) := rfl
theorem t24 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n24.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n24.eval (envIS s a sa ssa) := rfl
theorem t25 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n25.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n25.eval (envIS s a sa ssa) := rfl
theorem t26 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n26.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n26.eval (envIS s a sa ssa) := rfl
theorem t27 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n27.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n27.eval (envIS s a sa ssa) := rfl
theorem t28 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n28.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n28.eval (envIS s a sa ssa) := rfl
theorem t29 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n29.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n29.eval (envIS s a sa ssa) := rfl
theorem t30 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n30.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n30.eval (envIS s a sa ssa) := rfl
theorem t31 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n31.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n31.eval (envIS s a sa ssa) := rfl
theorem t32 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n32.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n32.eval (envIS s a sa ssa) := rfl
theorem t33 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n33.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n33.eval (envIS s a sa ssa) := rfl
theorem t34 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n34.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n34.eval (envIS s a sa ssa) := rfl
theorem t35 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n35.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n35.eval (envIS s a sa ssa) := rfl
theorem t36 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n36.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n36.eval (envIS s a sa ssa) := rfl
theorem t37 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n37.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n37.eval (envIS s a sa ssa) := rfl
theorem t38 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n38.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n38.eval (envIS s a sa ssa) := rfl
theorem t39 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n39.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n39.eval (envIS s a sa ssa) := rfl
theorem t40 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n40.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n40.eval (envIS s a sa ssa) := rfl
theorem t41 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n41.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n41.eval (envIS s a sa ssa) := rfl
theorem t42 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n42.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n42.eval (envIS s a sa ssa) := rfl
theorem t43 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n43.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n43.eval (envIS s a sa ssa) := rfl
theorem t44 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n44.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n44.eval (envIS s a sa ssa) := rfl
theorem t45 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n45.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n45.eval (envIS s a sa ssa) := rfl
theorem t46 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n46.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n46.eval (envIS s a sa ssa) := rfl
theorem t47 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n47.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n47.eval (envIS s a sa ssa) := rfl
theorem t48 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n48.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n48.eval (envIS s a sa ssa) := rfl
theorem t49 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n49.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n49.eval (envIS s a sa ssa) := rfl
theorem t50 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n50.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n50.eval (envIS s a sa ssa) := rfl
theorem t51 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n51.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n51.eval (envIS s a sa ssa) := rfl
theorem t52 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n52.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n52.eval (envIS s a sa ssa) := rfl
theorem t53 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n53.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n53.eval (envIS s a sa ssa) := rfl
theorem t54 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n54.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n54.eval (envIS s a sa ssa) := rfl
theorem t55 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n55.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n55.eval (envIS s a sa ssa) := rfl
theorem t56 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n56.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n56.eval (envIS s a sa ssa) := rfl
theorem t57 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n57.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n57.eval (envIS s a sa ssa) := rfl
theorem t58 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n58.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n58.eval (envIS s a sa ssa) := rfl
theorem t59 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n59.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n59.eval (envIS s a sa ssa) := rfl
theorem t60 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n60.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n60.eval (envIS s a sa ssa) := rfl
theorem t61 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n61.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n61.eval (envIS s a sa ssa) := rfl
theorem t62 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n62.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n62.eval (envIS s a sa ssa) := rfl
theorem t63 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n63.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n63.eval (envIS s a sa ssa) := rfl
theorem t64 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n64.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n64.eval (envIS s a sa ssa) := rfl
theorem t65 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n65.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n65.eval (envIS s a sa ssa) := rfl
theorem t66 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n66.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n66.eval (envIS s a sa ssa) := rfl
theorem t67 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n67.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n67.eval (envIS s a sa ssa) := rfl
theorem t68 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n68.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n68.eval (envIS s a sa ssa) := rfl
theorem t69 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n69.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n69.eval (envIS s a sa ssa) := rfl
theorem t70 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n70.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n70.eval (envIS s a sa ssa) := rfl
theorem t71 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n71.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n71.eval (envIS s a sa ssa) := rfl
theorem t72 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n72.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n72.eval (envIS s a sa ssa) := rfl
theorem t73 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n73.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n73.eval (envIS s a sa ssa) := rfl
theorem t74 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n74.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n74.eval (envIS s a sa ssa) := rfl
theorem t75 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n75.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n75.eval (envIS s a sa ssa) := rfl
theorem t76 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n76.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n76.eval (envIS s a sa ssa) := rfl
theorem t95 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n95.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n77.eval (envIS s a sa ssa) := rfl
theorem t96 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n96.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n78.eval (envIS s a sa ssa) := rfl
theorem t97 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n97.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n79.eval (envIS s a sa ssa) := rfl
theorem t98 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n98.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n80.eval (envIS s a sa ssa) := rfl
theorem t99 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n99.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n81.eval (envIS s a sa ssa) := rfl
theorem t100 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n100.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n82.eval (envIS s a sa ssa) := rfl
theorem t101 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n101.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n83.eval (envIS s a sa ssa) := rfl
theorem t102 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n102.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n84.eval (envIS s a sa ssa) := rfl
theorem t103 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n103.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n85.eval (envIS s a sa ssa) := rfl
theorem t104 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n104.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n86.eval (envIS s a sa ssa) := rfl
theorem t105 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n105.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n87.eval (envIS s a sa ssa) := rfl
theorem t106 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n106.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n88.eval (envIS s a sa ssa) := rfl
theorem t107 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n107.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n89.eval (envIS s a sa ssa) := rfl
theorem t108 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n108.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n90.eval (envIS s a sa ssa) := rfl
theorem t109 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n109.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n91.eval (envIS s a sa ssa) := rfl
theorem t110 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n110.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n92.eval (envIS s a sa ssa) := rfl
theorem t111 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n111.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n93.eval (envIS s a sa ssa) := rfl
theorem t112 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n112.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n94.eval (envIS s a sa ssa) := rfl
theorem t113 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n113.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n95.eval (envIS s a sa ssa) := rfl
theorem t114 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n114.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n96.eval (envIS s a sa ssa) := rfl
theorem t115 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n115.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n97.eval (envIS s a sa ssa) := rfl
theorem t116 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n116.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n98.eval (envIS s a sa ssa) := rfl
theorem t117 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n117.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n99.eval (envIS s a sa ssa) := rfl
theorem t118 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n118.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n100.eval (envIS s a sa ssa) := rfl
theorem t119 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n119.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n101.eval (envIS s a sa ssa) := rfl
theorem t120 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n120.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n102.eval (envIS s a sa ssa) := rfl
theorem t121 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n121.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n103.eval (envIS s a sa ssa) := rfl
theorem t122 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n122.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n104.eval (envIS s a sa ssa) := rfl
theorem t123 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n123.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n105.eval (envIS s a sa ssa) := rfl
theorem t124 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n124.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n106.eval (envIS s a sa ssa) := rfl
theorem t125 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n125.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n107.eval (envIS s a sa ssa) := rfl
theorem t126 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n126.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n108.eval (envIS s a sa ssa) := rfl
theorem t127 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n127.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n109.eval (envIS s a sa ssa) := rfl
theorem t128 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n128.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n110.eval (envIS s a sa ssa) := rfl
theorem t129 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n129.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n111.eval (envIS s a sa ssa) := rfl
theorem t130 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n130.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n112.eval (envIS s a sa ssa) := rfl
theorem t131 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n131.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n113.eval (envIS s a sa ssa) := rfl
theorem t132 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n132.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n114.eval (envIS s a sa ssa) := rfl
theorem t133 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n133.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n115.eval (envIS s a sa ssa) := rfl
theorem t134 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n134.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n116.eval (envIS s a sa ssa) := rfl
theorem t135 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n135.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n117.eval (envIS s a sa ssa) := rfl
theorem t136 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n136.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n118.eval (envIS s a sa ssa) := rfl
theorem t137 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n137.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n119.eval (envIS s a sa ssa) := rfl
theorem t138 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n138.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n120.eval (envIS s a sa ssa) := rfl
theorem t142 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n142.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n121.eval (envIS s a sa ssa) := rfl
theorem t143 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n143.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n122.eval (envIS s a sa ssa) := rfl
theorem t144 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n144.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n123.eval (envIS s a sa ssa) := rfl
theorem t145 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n145.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n124.eval (envIS s a sa ssa) := rfl
theorem t149 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n149.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n125.eval (envIS s a sa ssa) := rfl
theorem t150 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n150.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n126.eval (envIS s a sa ssa) := rfl
theorem t151 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n151.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n127.eval (envIS s a sa ssa) := rfl
theorem t152 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n152.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n128.eval (envIS s a sa ssa) := rfl
theorem t156 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n156.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n129.eval (envIS s a sa ssa) := rfl
theorem t157 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n157.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n130.eval (envIS s a sa ssa) := rfl
theorem t158 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n158.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n131.eval (envIS s a sa ssa) := rfl
theorem t159 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n159.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n132.eval (envIS s a sa ssa) := rfl
theorem t163 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n163.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n133.eval (envIS s a sa ssa) := rfl
theorem t164 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n164.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n134.eval (envIS s a sa ssa) := rfl
theorem t165 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n165.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n135.eval (envIS s a sa ssa) := rfl
theorem t166 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n166.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n136.eval (envIS s a sa ssa) := rfl
theorem t167 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n167.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n137.eval (envIS s a sa ssa) := rfl
theorem t171 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n171.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n138.eval (envIS s a sa ssa) := rfl
theorem t172 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n172.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n139.eval (envIS s a sa ssa) := rfl
theorem t173 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n173.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n140.eval (envIS s a sa ssa) := rfl
theorem t174 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n174.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n141.eval (envIS s a sa ssa) := rfl
theorem u77 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n77.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n59.eval (envIS s b sb ssb) := rfl
theorem u78 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n78.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n60.eval (envIS s b sb ssb) := rfl
theorem u79 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n79.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n61.eval (envIS s b sb ssb) := rfl
theorem u80 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n80.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n62.eval (envIS s b sb ssb) := rfl
theorem u81 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n81.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n63.eval (envIS s b sb ssb) := rfl
theorem u82 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n82.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n64.eval (envIS s b sb ssb) := rfl
theorem u83 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n83.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n65.eval (envIS s b sb ssb) := rfl
theorem u84 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n84.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n66.eval (envIS s b sb ssb) := rfl
theorem u85 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n85.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n67.eval (envIS s b sb ssb) := rfl
theorem u86 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n86.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n68.eval (envIS s b sb ssb) := rfl
theorem u87 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n87.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n69.eval (envIS s b sb ssb) := rfl
theorem u88 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n88.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n70.eval (envIS s b sb ssb) := rfl
theorem u89 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n89.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n71.eval (envIS s b sb ssb) := rfl
theorem u90 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n90.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n72.eval (envIS s b sb ssb) := rfl
theorem u91 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n91.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n73.eval (envIS s b sb ssb) := rfl
theorem u92 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n92.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n74.eval (envIS s b sb ssb) := rfl
theorem u93 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n93.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n75.eval (envIS s b sb ssb) := rfl
theorem u94 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n94.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n76.eval (envIS s b sb ssb) := rfl
theorem u139 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n139.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n118.eval (envIS s b sb ssb) := rfl
theorem u140 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n140.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n119.eval (envIS s b sb ssb) := rfl
theorem u141 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n141.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n120.eval (envIS s b sb ssb) := rfl
theorem u146 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n146.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n122.eval (envIS s b sb ssb) := rfl
theorem u147 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n147.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n123.eval (envIS s b sb ssb) := rfl
theorem u148 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n148.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n124.eval (envIS s b sb ssb) := rfl
theorem u153 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n153.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n126.eval (envIS s b sb ssb) := rfl
theorem u154 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n154.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n127.eval (envIS s b sb ssb) := rfl
theorem u155 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n155.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n128.eval (envIS s b sb ssb) := rfl
theorem u160 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n160.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n130.eval (envIS s b sb ssb) := rfl
theorem u161 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n161.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n131.eval (envIS s b sb ssb) := rfl
theorem u162 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n162.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n132.eval (envIS s b sb ssb) := rfl
theorem u168 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n168.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n135.eval (envIS s b sb ssb) := rfl
theorem u169 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n169.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n136.eval (envIS s b sb ssb) := rfl
theorem u170 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n170.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n137.eval (envIS s b sb ssb) := rfl
theorem u175 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n175.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n139.eval (envIS s b sb ssb) := rfl
theorem u176 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n176.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n140.eval (envIS s b sb ssb) := rfl
theorem u177 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n177.eval (envIBB s a sa ssa b sb ssb) = UsB.N.n141.eval (envIS s b sb ssb) := rfl

theorem e6 {s : Sh} (h : PreT s) (a sa ssa b sb ssb : ℤ) : N.n6.eval (envIBB s a sa ssa b sb ssb) = some (if s.T ≤ s.t then 1 else 0) :=
  (t6 s a sa ssa b sb ssb).trans (UsB.e6 h a sa ssa)
theorem e26 {s : Sh} (h : PreT s) (a sa ssa b sb ssb : ℤ) : N.n26.eval (envIBB s a sa ssa b sb ssb) = some (s.q) :=
  (t26 s a sa ssa b sb ssb).trans (UsB.e26 h a sa ssa)
theorem e41 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n41.eval (envIBB s a sa ssa b sb ssb) = some (8 * s.r) :=
  (t41 s a sa ssa b sb ssb).trans (UsB.e41 h a sa ssa)
theorem e47 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n47.eval (envIBB s a sa ssa b sb ssb) = some (if s.n < 8 * s.r + 8 then 1 else 0) :=
  (t47 s a sa ssa b sb ssb).trans (UsB.e47 h a sa ssa)
theorem e49 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n49.eval (envIBB s a sa ssa b sb ssb) = some (s.P + 16 * s.r) :=
  (t49 s a sa ssa b sb ssb).trans (UsB.e49 h a sa ssa)
theorem e53 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n53.eval (envIBB s a sa ssa b sb ssb) = some (s.P + 16 * s.r) :=
  (t53 s a sa ssa b sb ssb).trans (UsB.e53 h a sa ssa)
theorem e55 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n55.eval (envIBB s a sa ssa b sb ssb) = some ((s.P + 16 * s.r) + 4) :=
  (t55 s a sa ssa b sb ssb).trans (UsB.e55 h a sa ssa)
theorem e56 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n56.eval (envIBB s a sa ssa b sb ssb) = some ((s.P + 16 * s.r) + 8) :=
  (t56 s a sa ssa b sb ssb).trans (UsB.e56 h a sa ssa)
theorem e58 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n58.eval (envIBB s a sa ssa b sb ssb) = some ((s.P + 16 * s.r) + 12) :=
  (t58 s a sa ssa b sb ssb).trans (UsB.e58 h a sa ssa)
theorem e96 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n96.eval (envIBB s a sa ssa b sb ssb) = some (if s.n ≤ 8 * s.r then 1 else 0) :=
  (t96 s a sa ssa b sb ssb).trans (UsB.e78 h a sa ssa)
theorem e101 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n101.eval (envIBB s a sa ssa b sb ssb) = some (if s.n ≤ 8 * s.r + 1 then 1 else 0) :=
  (t101 s a sa ssa b sb ssb).trans (UsB.e83 h a sa ssa)
theorem e106 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n106.eval (envIBB s a sa ssa b sb ssb) = some (if s.n ≤ 8 * s.r + 2 then 1 else 0) :=
  (t106 s a sa ssa b sb ssb).trans (UsB.e88 h a sa ssa)
theorem e111 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n111.eval (envIBB s a sa ssa b sb ssb) = some (if s.n ≤ 8 * s.r + 3 then 1 else 0) :=
  (t111 s a sa ssa b sb ssb).trans (UsB.e93 h a sa ssa)
theorem e116 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n116.eval (envIBB s a sa ssa b sb ssb) = some (if s.n ≤ 8 * s.r + 4 then 1 else 0) :=
  (t116 s a sa ssa b sb ssb).trans (UsB.e98 h a sa ssa)
theorem e122 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n122.eval (envIBB s a sa ssa b sb ssb) = some (if s.n ≤ 8 * s.r + 5 then 1 else 0) :=
  (t122 s a sa ssa b sb ssb).trans (UsB.e104 h a sa ssa)
theorem e128 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n128.eval (envIBB s a sa ssa b sb ssb) = some (if s.n ≤ 8 * s.r + 6 then 1 else 0) :=
  (t128 s a sa ssa b sb ssb).trans (UsB.e110 h a sa ssa)
theorem e134 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n134.eval (envIBB s a sa ssa b sb ssb) = some (if s.n ≤ 8 * s.r + 7 then 1 else 0) :=
  (t134 s a sa ssa b sb ssb).trans (UsB.e116 h a sa ssa)
theorem e135 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n135.eval (envIBB s a sa ssa b sb ssb) = some ((s.P + 16 * s.r) + 2) :=
  (t135 s a sa ssa b sb ssb).trans (UsB.e117 h a sa ssa)
theorem e142 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n142.eval (envIBB s a sa ssa b sb ssb) = some ((s.P + 16 * s.r) + 4) :=
  (t142 s a sa ssa b sb ssb).trans (UsB.e121 h a sa ssa)
theorem e149 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n149.eval (envIBB s a sa ssa b sb ssb) = some ((s.P + 16 * s.r) + 6) :=
  (t149 s a sa ssa b sb ssb).trans (UsB.e125 h a sa ssa)
theorem e156 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n156.eval (envIBB s a sa ssa b sb ssb) = some ((s.P + 16 * s.r) + 8) :=
  (t156 s a sa ssa b sb ssb).trans (UsB.e129 h a sa ssa)
theorem e164 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n164.eval (envIBB s a sa ssa b sb ssb) = some ((s.P + 16 * s.r) + 10) :=
  (t164 s a sa ssa b sb ssb).trans (UsB.e134 h a sa ssa)
theorem e171 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n171.eval (envIBB s a sa ssa b sb ssb) = some ((s.P + 16 * s.r) + 12) :=
  (t171 s a sa ssa b sb ssb).trans (UsB.e138 h a sa ssa)

theorem e68 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n68.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s a sa + 2 * ((8 * s.r) * ssa)) :=
  (t68 s a sa ssa b sb ssb).trans (UsB.e68 h hs.1)
theorem e70 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n70.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s a sa + 2 * ((8 * s.r + 1) * ssa)) :=
  (t70 s a sa ssa b sb ssb).trans (UsB.e70 h hs.1)
theorem e71 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n71.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s a sa + 2 * ((8 * s.r + 2) * ssa)) :=
  (t71 s a sa ssa b sb ssb).trans (UsB.e71 h hs.1)
theorem e72 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n72.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s a sa + 2 * ((8 * s.r + 3) * ssa)) :=
  (t72 s a sa ssa b sb ssb).trans (UsB.e72 h hs.1)
theorem e73 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n73.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s a sa + 2 * ((8 * s.r + 4) * ssa)) :=
  (t73 s a sa ssa b sb ssb).trans (UsB.e73 h hs.1)
theorem e74 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n74.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s a sa + 2 * ((8 * s.r + 5) * ssa)) :=
  (t74 s a sa ssa b sb ssb).trans (UsB.e74 h hs.1)
theorem e75 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n75.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s a sa + 2 * ((8 * s.r + 6) * ssa)) :=
  (t75 s a sa ssa b sb ssb).trans (UsB.e75 h hs.1)
theorem e76 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n76.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s a sa + 2 * ((8 * s.r + 7) * ssa)) :=
  (t76 s a sa ssa b sb ssb).trans (UsB.e76 h hs.1)
theorem e138 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n138.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s a sa + 2 * ((8 * s.r + 1) * ssa)) :=
  (t138 s a sa ssa b sb ssb).trans (UsB.e120 h hs.1)
theorem e145 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n145.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s a sa + 2 * ((8 * s.r + 2) * ssa)) :=
  (t145 s a sa ssa b sb ssb).trans (UsB.e124 h hs.1)
theorem e152 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n152.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s a sa + 2 * ((8 * s.r + 3) * ssa)) :=
  (t152 s a sa ssa b sb ssb).trans (UsB.e128 h hs.1)
theorem e159 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n159.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s a sa + 2 * ((8 * s.r + 4) * ssa)) :=
  (t159 s a sa ssa b sb ssb).trans (UsB.e132 h hs.1)
theorem e167 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n167.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s a sa + 2 * ((8 * s.r + 5) * ssa)) :=
  (t167 s a sa ssa b sb ssb).trans (UsB.e137 h hs.1)
theorem e174 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n174.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s a sa + 2 * ((8 * s.r + 6) * ssa)) :=
  (t174 s a sa ssa b sb ssb).trans (UsB.e141 h hs.1)
theorem e86 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n86.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r) * ssb)) :=
  (u86 s a sa ssa b sb ssb).trans (UsB.e68 h hs.2)
theorem e88 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n88.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 1) * ssb)) :=
  (u88 s a sa ssa b sb ssb).trans (UsB.e70 h hs.2)
theorem e89 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n89.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 2) * ssb)) :=
  (u89 s a sa ssa b sb ssb).trans (UsB.e71 h hs.2)
theorem e90 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n90.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 3) * ssb)) :=
  (u90 s a sa ssa b sb ssb).trans (UsB.e72 h hs.2)
theorem e91 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n91.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 4) * ssb)) :=
  (u91 s a sa ssa b sb ssb).trans (UsB.e73 h hs.2)
theorem e92 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n92.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 5) * ssb)) :=
  (u92 s a sa ssa b sb ssb).trans (UsB.e74 h hs.2)
theorem e93 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n93.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 6) * ssb)) :=
  (u93 s a sa ssa b sb ssb).trans (UsB.e75 h hs.2)
theorem e94 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n94.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 7) * ssb)) :=
  (u94 s a sa ssa b sb ssb).trans (UsB.e76 h hs.2)
theorem e141 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n141.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 1) * ssb)) :=
  (u141 s a sa ssa b sb ssb).trans (UsB.e120 h hs.2)
theorem e148 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n148.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 2) * ssb)) :=
  (u148 s a sa ssa b sb ssb).trans (UsB.e124 h hs.2)
theorem e155 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n155.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 3) * ssb)) :=
  (u155 s a sa ssa b sb ssb).trans (UsB.e128 h hs.2)
theorem e162 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n162.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 4) * ssb)) :=
  (u162 s a sa ssa b sb ssb).trans (UsB.e132 h hs.2)
theorem e170 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n170.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 5) * ssb)) :=
  (u170 s a sa ssa b sb ssb).trans (UsB.e137 h hs.2)
theorem e177 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n177.eval (envIBB s a sa ssa b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 6) * ssb)) :=
  (u177 s a sa ssa b sb ssb).trans (UsB.e141 h hs.2)

end Sol.UsBB
