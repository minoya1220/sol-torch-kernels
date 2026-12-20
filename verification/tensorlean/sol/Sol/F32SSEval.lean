import Sol.F32SSNodes
import Sol.F32SEval

/-! # Address facts for the fp32 two-input kernel with both inputs strided

Each term of this kernel is a term of the strided one-input kernel (`F32SEval.lean`) with the
parameters at other offsets: the output addresses and guards, and the first input's reads, evaluate
exactly like that kernel's under the first input's pointer, row stride and element step (`t`, `rfl`);
the second input's reads evaluate like that kernel's reads under the second input's (`u`, `rfl`). So
every lemma carries over: element `k` of the thread's row is read at `a + 4 q sa + 4 (k ssa)` and
`b + 4 q sb + 4 (k ssb)`. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.F32SS
open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P PreT PreW qW rFacts ptrFacts)
open Sol.F32S (envIS PreS Sh.AS)

/-- The kernel's integer valuation: both inputs' pointers, row strides and element steps from the
arguments, the output and launch values from the shape. -/
def envISS (s : Sh) (a sa ssa b sb ssb : ℤ) : Var → Option ℤ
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

theorem t0 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n0.eval (envISS s a sa ssa b sb ssb) = F32S.N.n0.eval (envIS s a sa ssa) := rfl
theorem t1 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n1.eval (envISS s a sa ssa b sb ssb) = F32S.N.n1.eval (envIS s a sa ssa) := rfl
theorem t2 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n2.eval (envISS s a sa ssa b sb ssb) = F32S.N.n2.eval (envIS s a sa ssa) := rfl
theorem t3 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n3.eval (envISS s a sa ssa b sb ssb) = F32S.N.n3.eval (envIS s a sa ssa) := rfl
theorem t4 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n4.eval (envISS s a sa ssa b sb ssb) = F32S.N.n4.eval (envIS s a sa ssa) := rfl
theorem t5 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n5.eval (envISS s a sa ssa b sb ssb) = F32S.N.n5.eval (envIS s a sa ssa) := rfl
theorem t6 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n6.eval (envISS s a sa ssa b sb ssb) = F32S.N.n6.eval (envIS s a sa ssa) := rfl
theorem t7 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n7.eval (envISS s a sa ssa b sb ssb) = F32S.N.n7.eval (envIS s a sa ssa) := rfl
theorem t8 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n8.eval (envISS s a sa ssa b sb ssb) = F32S.N.n8.eval (envIS s a sa ssa) := rfl
theorem t9 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n9.eval (envISS s a sa ssa b sb ssb) = F32S.N.n9.eval (envIS s a sa ssa) := rfl
theorem t10 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n10.eval (envISS s a sa ssa b sb ssb) = F32S.N.n10.eval (envIS s a sa ssa) := rfl
theorem t11 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n11.eval (envISS s a sa ssa b sb ssb) = F32S.N.n11.eval (envIS s a sa ssa) := rfl
theorem t12 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n12.eval (envISS s a sa ssa b sb ssb) = F32S.N.n12.eval (envIS s a sa ssa) := rfl
theorem t13 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n13.eval (envISS s a sa ssa b sb ssb) = F32S.N.n13.eval (envIS s a sa ssa) := rfl
theorem t14 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n14.eval (envISS s a sa ssa b sb ssb) = F32S.N.n14.eval (envIS s a sa ssa) := rfl
theorem t15 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n15.eval (envISS s a sa ssa b sb ssb) = F32S.N.n15.eval (envIS s a sa ssa) := rfl
theorem t16 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n16.eval (envISS s a sa ssa b sb ssb) = F32S.N.n16.eval (envIS s a sa ssa) := rfl
theorem t17 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n17.eval (envISS s a sa ssa b sb ssb) = F32S.N.n17.eval (envIS s a sa ssa) := rfl
theorem t18 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n18.eval (envISS s a sa ssa b sb ssb) = F32S.N.n18.eval (envIS s a sa ssa) := rfl
theorem t19 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n19.eval (envISS s a sa ssa b sb ssb) = F32S.N.n19.eval (envIS s a sa ssa) := rfl
theorem t20 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n20.eval (envISS s a sa ssa b sb ssb) = F32S.N.n20.eval (envIS s a sa ssa) := rfl
theorem t21 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n21.eval (envISS s a sa ssa b sb ssb) = F32S.N.n21.eval (envIS s a sa ssa) := rfl
theorem t22 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n22.eval (envISS s a sa ssa b sb ssb) = F32S.N.n22.eval (envIS s a sa ssa) := rfl
theorem t23 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n23.eval (envISS s a sa ssa b sb ssb) = F32S.N.n23.eval (envIS s a sa ssa) := rfl
theorem t24 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n24.eval (envISS s a sa ssa b sb ssb) = F32S.N.n24.eval (envIS s a sa ssa) := rfl
theorem t25 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n25.eval (envISS s a sa ssa b sb ssb) = F32S.N.n25.eval (envIS s a sa ssa) := rfl
theorem t26 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n26.eval (envISS s a sa ssa b sb ssb) = F32S.N.n26.eval (envIS s a sa ssa) := rfl
theorem t27 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n27.eval (envISS s a sa ssa b sb ssb) = F32S.N.n27.eval (envIS s a sa ssa) := rfl
theorem t28 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n28.eval (envISS s a sa ssa b sb ssb) = F32S.N.n28.eval (envIS s a sa ssa) := rfl
theorem t29 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n29.eval (envISS s a sa ssa b sb ssb) = F32S.N.n29.eval (envIS s a sa ssa) := rfl
theorem t30 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n30.eval (envISS s a sa ssa b sb ssb) = F32S.N.n30.eval (envIS s a sa ssa) := rfl
theorem t31 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n31.eval (envISS s a sa ssa b sb ssb) = F32S.N.n31.eval (envIS s a sa ssa) := rfl
theorem t32 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n32.eval (envISS s a sa ssa b sb ssb) = F32S.N.n32.eval (envIS s a sa ssa) := rfl
theorem t33 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n33.eval (envISS s a sa ssa b sb ssb) = F32S.N.n33.eval (envIS s a sa ssa) := rfl
theorem t34 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n34.eval (envISS s a sa ssa b sb ssb) = F32S.N.n34.eval (envIS s a sa ssa) := rfl
theorem t35 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n35.eval (envISS s a sa ssa b sb ssb) = F32S.N.n35.eval (envIS s a sa ssa) := rfl
theorem t36 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n36.eval (envISS s a sa ssa b sb ssb) = F32S.N.n36.eval (envIS s a sa ssa) := rfl
theorem t37 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n37.eval (envISS s a sa ssa b sb ssb) = F32S.N.n37.eval (envIS s a sa ssa) := rfl
theorem t38 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n38.eval (envISS s a sa ssa b sb ssb) = F32S.N.n38.eval (envIS s a sa ssa) := rfl
theorem t39 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n39.eval (envISS s a sa ssa b sb ssb) = F32S.N.n39.eval (envIS s a sa ssa) := rfl
theorem t40 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n40.eval (envISS s a sa ssa b sb ssb) = F32S.N.n40.eval (envIS s a sa ssa) := rfl
theorem t41 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n41.eval (envISS s a sa ssa b sb ssb) = F32S.N.n41.eval (envIS s a sa ssa) := rfl
theorem t42 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n42.eval (envISS s a sa ssa b sb ssb) = F32S.N.n42.eval (envIS s a sa ssa) := rfl
theorem t43 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n43.eval (envISS s a sa ssa b sb ssb) = F32S.N.n43.eval (envIS s a sa ssa) := rfl
theorem t44 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n44.eval (envISS s a sa ssa b sb ssb) = F32S.N.n44.eval (envIS s a sa ssa) := rfl
theorem t45 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n45.eval (envISS s a sa ssa b sb ssb) = F32S.N.n45.eval (envIS s a sa ssa) := rfl
theorem t46 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n46.eval (envISS s a sa ssa b sb ssb) = F32S.N.n46.eval (envIS s a sa ssa) := rfl
theorem t47 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n47.eval (envISS s a sa ssa b sb ssb) = F32S.N.n47.eval (envIS s a sa ssa) := rfl
theorem t48 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n48.eval (envISS s a sa ssa b sb ssb) = F32S.N.n48.eval (envIS s a sa ssa) := rfl
theorem t49 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n49.eval (envISS s a sa ssa b sb ssb) = F32S.N.n49.eval (envIS s a sa ssa) := rfl
theorem t50 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n50.eval (envISS s a sa ssa b sb ssb) = F32S.N.n50.eval (envIS s a sa ssa) := rfl
theorem t51 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n51.eval (envISS s a sa ssa b sb ssb) = F32S.N.n51.eval (envIS s a sa ssa) := rfl
theorem t52 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n52.eval (envISS s a sa ssa b sb ssb) = F32S.N.n52.eval (envIS s a sa ssa) := rfl
theorem t53 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n53.eval (envISS s a sa ssa b sb ssb) = F32S.N.n53.eval (envIS s a sa ssa) := rfl
theorem t54 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n54.eval (envISS s a sa ssa b sb ssb) = F32S.N.n54.eval (envIS s a sa ssa) := rfl
theorem t55 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n55.eval (envISS s a sa ssa b sb ssb) = F32S.N.n55.eval (envIS s a sa ssa) := rfl
theorem t56 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n56.eval (envISS s a sa ssa b sb ssb) = F32S.N.n56.eval (envIS s a sa ssa) := rfl
theorem t57 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n57.eval (envISS s a sa ssa b sb ssb) = F32S.N.n57.eval (envIS s a sa ssa) := rfl
theorem t58 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n58.eval (envISS s a sa ssa b sb ssb) = F32S.N.n58.eval (envIS s a sa ssa) := rfl
theorem t59 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n59.eval (envISS s a sa ssa b sb ssb) = F32S.N.n59.eval (envIS s a sa ssa) := rfl
theorem t60 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n60.eval (envISS s a sa ssa b sb ssb) = F32S.N.n60.eval (envIS s a sa ssa) := rfl
theorem t61 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n61.eval (envISS s a sa ssa b sb ssb) = F32S.N.n61.eval (envIS s a sa ssa) := rfl
theorem t62 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n62.eval (envISS s a sa ssa b sb ssb) = F32S.N.n62.eval (envIS s a sa ssa) := rfl
theorem t63 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n63.eval (envISS s a sa ssa b sb ssb) = F32S.N.n63.eval (envIS s a sa ssa) := rfl
theorem t64 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n64.eval (envISS s a sa ssa b sb ssb) = F32S.N.n64.eval (envIS s a sa ssa) := rfl
theorem t65 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n65.eval (envISS s a sa ssa b sb ssb) = F32S.N.n65.eval (envIS s a sa ssa) := rfl
theorem t66 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n66.eval (envISS s a sa ssa b sb ssb) = F32S.N.n66.eval (envIS s a sa ssa) := rfl
theorem t67 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n67.eval (envISS s a sa ssa b sb ssb) = F32S.N.n67.eval (envIS s a sa ssa) := rfl
theorem t68 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n68.eval (envISS s a sa ssa b sb ssb) = F32S.N.n68.eval (envIS s a sa ssa) := rfl
theorem t83 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n83.eval (envISS s a sa ssa b sb ssb) = F32S.N.n69.eval (envIS s a sa ssa) := rfl
theorem t84 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n84.eval (envISS s a sa ssa b sb ssb) = F32S.N.n70.eval (envIS s a sa ssa) := rfl
theorem t85 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n85.eval (envISS s a sa ssa b sb ssb) = F32S.N.n71.eval (envIS s a sa ssa) := rfl
theorem t86 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n86.eval (envISS s a sa ssa b sb ssb) = F32S.N.n72.eval (envIS s a sa ssa) := rfl
theorem t87 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n87.eval (envISS s a sa ssa b sb ssb) = F32S.N.n73.eval (envIS s a sa ssa) := rfl
theorem t88 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n88.eval (envISS s a sa ssa b sb ssb) = F32S.N.n74.eval (envIS s a sa ssa) := rfl
theorem t89 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n89.eval (envISS s a sa ssa b sb ssb) = F32S.N.n75.eval (envIS s a sa ssa) := rfl
theorem t90 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n90.eval (envISS s a sa ssa b sb ssb) = F32S.N.n76.eval (envIS s a sa ssa) := rfl
theorem t91 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n91.eval (envISS s a sa ssa b sb ssb) = F32S.N.n77.eval (envIS s a sa ssa) := rfl
theorem t92 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n92.eval (envISS s a sa ssa b sb ssb) = F32S.N.n78.eval (envIS s a sa ssa) := rfl
theorem t93 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n93.eval (envISS s a sa ssa b sb ssb) = F32S.N.n79.eval (envIS s a sa ssa) := rfl
theorem t94 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n94.eval (envISS s a sa ssa b sb ssb) = F32S.N.n80.eval (envIS s a sa ssa) := rfl
theorem t95 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n95.eval (envISS s a sa ssa b sb ssb) = F32S.N.n81.eval (envIS s a sa ssa) := rfl
theorem t96 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n96.eval (envISS s a sa ssa b sb ssb) = F32S.N.n82.eval (envIS s a sa ssa) := rfl
theorem t97 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n97.eval (envISS s a sa ssa b sb ssb) = F32S.N.n83.eval (envIS s a sa ssa) := rfl
theorem t98 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n98.eval (envISS s a sa ssa b sb ssb) = F32S.N.n84.eval (envIS s a sa ssa) := rfl
theorem t99 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n99.eval (envISS s a sa ssa b sb ssb) = F32S.N.n85.eval (envIS s a sa ssa) := rfl
theorem t100 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n100.eval (envISS s a sa ssa b sb ssb) = F32S.N.n86.eval (envIS s a sa ssa) := rfl
theorem t101 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n101.eval (envISS s a sa ssa b sb ssb) = F32S.N.n87.eval (envIS s a sa ssa) := rfl
theorem t102 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n102.eval (envISS s a sa ssa b sb ssb) = F32S.N.n88.eval (envIS s a sa ssa) := rfl
theorem t103 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n103.eval (envISS s a sa ssa b sb ssb) = F32S.N.n89.eval (envIS s a sa ssa) := rfl
theorem t104 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n104.eval (envISS s a sa ssa b sb ssb) = F32S.N.n90.eval (envIS s a sa ssa) := rfl
theorem t108 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n108.eval (envISS s a sa ssa b sb ssb) = F32S.N.n91.eval (envIS s a sa ssa) := rfl
theorem t109 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n109.eval (envISS s a sa ssa b sb ssb) = F32S.N.n92.eval (envIS s a sa ssa) := rfl
theorem t110 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n110.eval (envISS s a sa ssa b sb ssb) = F32S.N.n93.eval (envIS s a sa ssa) := rfl
theorem t111 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n111.eval (envISS s a sa ssa b sb ssb) = F32S.N.n94.eval (envIS s a sa ssa) := rfl
theorem t115 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n115.eval (envISS s a sa ssa b sb ssb) = F32S.N.n95.eval (envIS s a sa ssa) := rfl
theorem t116 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n116.eval (envISS s a sa ssa b sb ssb) = F32S.N.n96.eval (envIS s a sa ssa) := rfl
theorem t117 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n117.eval (envISS s a sa ssa b sb ssb) = F32S.N.n97.eval (envIS s a sa ssa) := rfl
theorem t118 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n118.eval (envISS s a sa ssa b sb ssb) = F32S.N.n98.eval (envIS s a sa ssa) := rfl
theorem u69 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n69.eval (envISS s a sa ssa b sb ssb) = F32S.N.n55.eval (envIS s b sb ssb) := rfl
theorem u70 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n70.eval (envISS s a sa ssa b sb ssb) = F32S.N.n56.eval (envIS s b sb ssb) := rfl
theorem u71 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n71.eval (envISS s a sa ssa b sb ssb) = F32S.N.n57.eval (envIS s b sb ssb) := rfl
theorem u72 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n72.eval (envISS s a sa ssa b sb ssb) = F32S.N.n58.eval (envIS s b sb ssb) := rfl
theorem u73 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n73.eval (envISS s a sa ssa b sb ssb) = F32S.N.n59.eval (envIS s b sb ssb) := rfl
theorem u74 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n74.eval (envISS s a sa ssa b sb ssb) = F32S.N.n60.eval (envIS s b sb ssb) := rfl
theorem u75 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n75.eval (envISS s a sa ssa b sb ssb) = F32S.N.n61.eval (envIS s b sb ssb) := rfl
theorem u76 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n76.eval (envISS s a sa ssa b sb ssb) = F32S.N.n62.eval (envIS s b sb ssb) := rfl
theorem u77 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n77.eval (envISS s a sa ssa b sb ssb) = F32S.N.n63.eval (envIS s b sb ssb) := rfl
theorem u78 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n78.eval (envISS s a sa ssa b sb ssb) = F32S.N.n64.eval (envIS s b sb ssb) := rfl
theorem u79 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n79.eval (envISS s a sa ssa b sb ssb) = F32S.N.n65.eval (envIS s b sb ssb) := rfl
theorem u80 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n80.eval (envISS s a sa ssa b sb ssb) = F32S.N.n66.eval (envIS s b sb ssb) := rfl
theorem u81 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n81.eval (envISS s a sa ssa b sb ssb) = F32S.N.n67.eval (envIS s b sb ssb) := rfl
theorem u82 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n82.eval (envISS s a sa ssa b sb ssb) = F32S.N.n68.eval (envIS s b sb ssb) := rfl
theorem u105 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n105.eval (envISS s a sa ssa b sb ssb) = F32S.N.n88.eval (envIS s b sb ssb) := rfl
theorem u106 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n106.eval (envISS s a sa ssa b sb ssb) = F32S.N.n89.eval (envIS s b sb ssb) := rfl
theorem u107 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n107.eval (envISS s a sa ssa b sb ssb) = F32S.N.n90.eval (envIS s b sb ssb) := rfl
theorem u112 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n112.eval (envISS s a sa ssa b sb ssb) = F32S.N.n92.eval (envIS s b sb ssb) := rfl
theorem u113 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n113.eval (envISS s a sa ssa b sb ssb) = F32S.N.n93.eval (envIS s b sb ssb) := rfl
theorem u114 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n114.eval (envISS s a sa ssa b sb ssb) = F32S.N.n94.eval (envIS s b sb ssb) := rfl
theorem u119 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n119.eval (envISS s a sa ssa b sb ssb) = F32S.N.n96.eval (envIS s b sb ssb) := rfl
theorem u120 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n120.eval (envISS s a sa ssa b sb ssb) = F32S.N.n97.eval (envIS s b sb ssb) := rfl
theorem u121 (s : Sh) (a sa ssa b sb ssb : ℤ) : N.n121.eval (envISS s a sa ssa b sb ssb) = F32S.N.n98.eval (envIS s b sb ssb) := rfl

theorem e6 {s : Sh} (h : PreT s) (a sa ssa b sb ssb : ℤ) : N.n6.eval (envISS s a sa ssa b sb ssb) = some (if s.T ≤ s.t then 1 else 0) :=
  (t6 s a sa ssa b sb ssb).trans (F32S.e6 h a sa ssa)
theorem e26 {s : Sh} (h : PreT s) (a sa ssa b sb ssb : ℤ) : N.n26.eval (envISS s a sa ssa b sb ssb) = some (s.q) :=
  (t26 s a sa ssa b sb ssb).trans (F32S.e26 h a sa ssa)
theorem e39 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n39.eval (envISS s a sa ssa b sb ssb) = some (4 * s.r) :=
  (t39 s a sa ssa b sb ssb).trans (F32S.e39 h a sa ssa)
theorem e45 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n45.eval (envISS s a sa ssa b sb ssb) = some (if s.n < 4 * s.r + 4 then 1 else 0) :=
  (t45 s a sa ssa b sb ssb).trans (F32S.e45 h a sa ssa)
theorem e47 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n47.eval (envISS s a sa ssa b sb ssb) = some (s.P + 16 * s.r) :=
  (t47 s a sa ssa b sb ssb).trans (F32S.e47 h a sa ssa)
theorem e51 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n51.eval (envISS s a sa ssa b sb ssb) = some (s.P + 16 * s.r) :=
  (t51 s a sa ssa b sb ssb).trans (F32S.e51 h a sa ssa)
theorem e52 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n52.eval (envISS s a sa ssa b sb ssb) = some ((s.P + 16 * s.r) + 4) :=
  (t52 s a sa ssa b sb ssb).trans (F32S.e52 h a sa ssa)
theorem e53 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n53.eval (envISS s a sa ssa b sb ssb) = some ((s.P + 16 * s.r) + 8) :=
  (t53 s a sa ssa b sb ssb).trans (F32S.e53 h a sa ssa)
theorem e54 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n54.eval (envISS s a sa ssa b sb ssb) = some ((s.P + 16 * s.r) + 12) :=
  (t54 s a sa ssa b sb ssb).trans (F32S.e54 h a sa ssa)
theorem e84 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n84.eval (envISS s a sa ssa b sb ssb) = some (if s.n ≤ 4 * s.r then 1 else 0) :=
  (t84 s a sa ssa b sb ssb).trans (F32S.e70 h a sa ssa)
theorem e89 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n89.eval (envISS s a sa ssa b sb ssb) = some (if s.n ≤ 4 * s.r + 1 then 1 else 0) :=
  (t89 s a sa ssa b sb ssb).trans (F32S.e75 h a sa ssa)
theorem e94 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n94.eval (envISS s a sa ssa b sb ssb) = some (if s.n ≤ 4 * s.r + 2 then 1 else 0) :=
  (t94 s a sa ssa b sb ssb).trans (F32S.e80 h a sa ssa)
theorem e100 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n100.eval (envISS s a sa ssa b sb ssb) = some (if s.n ≤ 4 * s.r + 3 then 1 else 0) :=
  (t100 s a sa ssa b sb ssb).trans (F32S.e86 h a sa ssa)
theorem e101 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n101.eval (envISS s a sa ssa b sb ssb) = some ((s.P + 16 * s.r) + 4) :=
  (t101 s a sa ssa b sb ssb).trans (F32S.e87 h a sa ssa)
theorem e108 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n108.eval (envISS s a sa ssa b sb ssb) = some ((s.P + 16 * s.r) + 8) :=
  (t108 s a sa ssa b sb ssb).trans (F32S.e91 h a sa ssa)
theorem e115 {s : Sh} (h : PreW s) (a sa ssa b sb ssb : ℤ) : N.n115.eval (envISS s a sa ssa b sb ssb) = some ((s.P + 16 * s.r) + 12) :=
  (t115 s a sa ssa b sb ssb).trans (F32S.e95 h a sa ssa)

theorem e64 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n64.eval (envISS s a sa ssa b sb ssb) = some (Sh.AS s a sa + 4 * ((4 * s.r) * ssa)) :=
  (t64 s a sa ssa b sb ssb).trans (F32S.e64 h hs.1)
theorem e66 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n66.eval (envISS s a sa ssa b sb ssb) = some (Sh.AS s a sa + 4 * ((4 * s.r + 1) * ssa)) :=
  (t66 s a sa ssa b sb ssb).trans (F32S.e66 h hs.1)
theorem e67 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n67.eval (envISS s a sa ssa b sb ssb) = some (Sh.AS s a sa + 4 * ((4 * s.r + 2) * ssa)) :=
  (t67 s a sa ssa b sb ssb).trans (F32S.e67 h hs.1)
theorem e68 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n68.eval (envISS s a sa ssa b sb ssb) = some (Sh.AS s a sa + 4 * ((4 * s.r + 3) * ssa)) :=
  (t68 s a sa ssa b sb ssb).trans (F32S.e68 h hs.1)
theorem e104 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n104.eval (envISS s a sa ssa b sb ssb) = some (Sh.AS s a sa + 4 * ((4 * s.r + 1) * ssa)) :=
  (t104 s a sa ssa b sb ssb).trans (F32S.e90 h hs.1)
theorem e111 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n111.eval (envISS s a sa ssa b sb ssb) = some (Sh.AS s a sa + 4 * ((4 * s.r + 2) * ssa)) :=
  (t111 s a sa ssa b sb ssb).trans (F32S.e94 h hs.1)
theorem e118 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n118.eval (envISS s a sa ssa b sb ssb) = some (Sh.AS s a sa + 4 * ((4 * s.r + 3) * ssa)) :=
  (t118 s a sa ssa b sb ssb).trans (F32S.e98 h hs.1)
theorem e78 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n78.eval (envISS s a sa ssa b sb ssb) = some (Sh.AS s b sb + 4 * ((4 * s.r) * ssb)) :=
  (u78 s a sa ssa b sb ssb).trans (F32S.e64 h hs.2)
theorem e80 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n80.eval (envISS s a sa ssa b sb ssb) = some (Sh.AS s b sb + 4 * ((4 * s.r + 1) * ssb)) :=
  (u80 s a sa ssa b sb ssb).trans (F32S.e66 h hs.2)
theorem e81 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n81.eval (envISS s a sa ssa b sb ssb) = some (Sh.AS s b sb + 4 * ((4 * s.r + 2) * ssb)) :=
  (u81 s a sa ssa b sb ssb).trans (F32S.e67 h hs.2)
theorem e82 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n82.eval (envISS s a sa ssa b sb ssb) = some (Sh.AS s b sb + 4 * ((4 * s.r + 3) * ssb)) :=
  (u82 s a sa ssa b sb ssb).trans (F32S.e68 h hs.2)
theorem e107 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n107.eval (envISS s a sa ssa b sb ssb) = some (Sh.AS s b sb + 4 * ((4 * s.r + 1) * ssb)) :=
  (u107 s a sa ssa b sb ssb).trans (F32S.e90 h hs.2)
theorem e114 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n114.eval (envISS s a sa ssa b sb ssb) = some (Sh.AS s b sb + 4 * ((4 * s.r + 2) * ssb)) :=
  (u114 s a sa ssa b sb ssb).trans (F32S.e94 h hs.2)
theorem e121 {s : Sh} (h : PreW s) {a sa ssa b sb ssb : ℤ} (hs : PreSS s a sa ssa b sb ssb) :
    N.n121.eval (envISS s a sa ssa b sb ssb) = some (Sh.AS s b sb + 4 * ((4 * s.r + 3) * ssb)) :=
  (u121 s a sa ssa b sb ssb).trans (F32S.e98 h hs.2)

end Sol.F32SS
