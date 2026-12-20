import Sol.F32S3Nodes
import Sol.F32SEval

/-! # Address facts for the fp32 three-input kernel with all inputs strided

As `F32SSEval.lean` with a third input: every term is a term of the strided one-input kernel
(`F32SEval.lean`) with the parameters at other offsets, evaluated under the first input's pointer, row
stride and element step (`t`), the second's (`u`) or the third's (`v`), all by `rfl`. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.F32S3
open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P PreT PreW qW rFacts ptrFacts)
open Sol.F32S (envIS PreS Sh.AS)

/-- The kernel's integer valuation: the inputs' pointers, row strides and element steps from the
arguments, the output and launch values from the shape. -/
def envI3 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : Var → Option ℤ
  | .tid => some s.tid
  | .sreg .ctaidX => some s.cx
  | .param 0 .w64 => some a
  | .param 8 .w64 => some b
  | .param 16 .w64 => some c
  | .param 24 .w64 => some s.o
  | .param 32 .w32 => some s.n
  | .param 36 .w32 => some s.W
  | .param 40 .w32 => some s.T
  | .param 48 .w32 => some sa
  | .param 52 .w32 => some sb
  | .param 56 .w32 => some sc
  | .param 60 .w32 => some s.so
  | .param 64 .w32 => some ssa
  | .param 68 .w32 => some ssb
  | .param 72 .w32 => some ssc
  | _ => none

/-- All three inputs meet the strided one-input kernel's input conditions. -/
def PreS3 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : Prop :=
  PreS s a sa ssa ∧ PreS s b sb ssb ∧ PreS s c sc ssc

theorem t0 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n0.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n0.eval (envIS s a sa ssa) := rfl
theorem t1 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n1.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n1.eval (envIS s a sa ssa) := rfl
theorem t2 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n2.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n2.eval (envIS s a sa ssa) := rfl
theorem t3 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n3.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n3.eval (envIS s a sa ssa) := rfl
theorem t4 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n4.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n4.eval (envIS s a sa ssa) := rfl
theorem t5 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n5.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n5.eval (envIS s a sa ssa) := rfl
theorem t6 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n6.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n6.eval (envIS s a sa ssa) := rfl
theorem t7 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n7.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n7.eval (envIS s a sa ssa) := rfl
theorem t8 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n8.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n8.eval (envIS s a sa ssa) := rfl
theorem t9 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n9.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n9.eval (envIS s a sa ssa) := rfl
theorem t10 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n10.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n10.eval (envIS s a sa ssa) := rfl
theorem t11 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n11.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n11.eval (envIS s a sa ssa) := rfl
theorem t12 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n12.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n12.eval (envIS s a sa ssa) := rfl
theorem t13 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n13.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n13.eval (envIS s a sa ssa) := rfl
theorem t14 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n14.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n14.eval (envIS s a sa ssa) := rfl
theorem t15 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n15.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n15.eval (envIS s a sa ssa) := rfl
theorem t16 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n16.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n16.eval (envIS s a sa ssa) := rfl
theorem t17 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n17.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n17.eval (envIS s a sa ssa) := rfl
theorem t18 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n18.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n18.eval (envIS s a sa ssa) := rfl
theorem t19 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n19.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n19.eval (envIS s a sa ssa) := rfl
theorem t20 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n20.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n20.eval (envIS s a sa ssa) := rfl
theorem t21 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n21.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n21.eval (envIS s a sa ssa) := rfl
theorem t22 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n22.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n22.eval (envIS s a sa ssa) := rfl
theorem t23 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n23.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n23.eval (envIS s a sa ssa) := rfl
theorem t24 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n24.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n24.eval (envIS s a sa ssa) := rfl
theorem t25 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n25.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n25.eval (envIS s a sa ssa) := rfl
theorem t26 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n26.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n26.eval (envIS s a sa ssa) := rfl
theorem t27 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n27.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n27.eval (envIS s a sa ssa) := rfl
theorem t28 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n28.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n28.eval (envIS s a sa ssa) := rfl
theorem t29 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n29.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n29.eval (envIS s a sa ssa) := rfl
theorem t30 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n30.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n30.eval (envIS s a sa ssa) := rfl
theorem t31 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n31.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n31.eval (envIS s a sa ssa) := rfl
theorem t32 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n32.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n32.eval (envIS s a sa ssa) := rfl
theorem t33 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n33.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n33.eval (envIS s a sa ssa) := rfl
theorem t34 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n34.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n34.eval (envIS s a sa ssa) := rfl
theorem t35 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n35.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n35.eval (envIS s a sa ssa) := rfl
theorem t36 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n36.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n36.eval (envIS s a sa ssa) := rfl
theorem t37 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n37.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n37.eval (envIS s a sa ssa) := rfl
theorem t38 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n38.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n38.eval (envIS s a sa ssa) := rfl
theorem t39 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n39.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n39.eval (envIS s a sa ssa) := rfl
theorem t40 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n40.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n40.eval (envIS s a sa ssa) := rfl
theorem t41 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n41.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n41.eval (envIS s a sa ssa) := rfl
theorem t42 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n42.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n42.eval (envIS s a sa ssa) := rfl
theorem t43 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n43.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n43.eval (envIS s a sa ssa) := rfl
theorem t44 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n44.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n44.eval (envIS s a sa ssa) := rfl
theorem t45 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n45.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n45.eval (envIS s a sa ssa) := rfl
theorem t46 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n46.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n46.eval (envIS s a sa ssa) := rfl
theorem t47 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n47.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n47.eval (envIS s a sa ssa) := rfl
theorem t48 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n48.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n48.eval (envIS s a sa ssa) := rfl
theorem t49 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n49.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n49.eval (envIS s a sa ssa) := rfl
theorem t50 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n50.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n50.eval (envIS s a sa ssa) := rfl
theorem t51 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n51.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n51.eval (envIS s a sa ssa) := rfl
theorem t52 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n52.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n52.eval (envIS s a sa ssa) := rfl
theorem t53 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n53.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n53.eval (envIS s a sa ssa) := rfl
theorem t54 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n54.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n54.eval (envIS s a sa ssa) := rfl
theorem t55 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n55.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n55.eval (envIS s a sa ssa) := rfl
theorem t56 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n56.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n56.eval (envIS s a sa ssa) := rfl
theorem t57 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n57.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n57.eval (envIS s a sa ssa) := rfl
theorem t58 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n58.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n58.eval (envIS s a sa ssa) := rfl
theorem t59 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n59.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n59.eval (envIS s a sa ssa) := rfl
theorem t60 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n60.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n60.eval (envIS s a sa ssa) := rfl
theorem t61 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n61.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n61.eval (envIS s a sa ssa) := rfl
theorem t62 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n62.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n62.eval (envIS s a sa ssa) := rfl
theorem t63 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n63.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n63.eval (envIS s a sa ssa) := rfl
theorem t64 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n64.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n64.eval (envIS s a sa ssa) := rfl
theorem t65 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n65.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n65.eval (envIS s a sa ssa) := rfl
theorem t66 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n66.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n66.eval (envIS s a sa ssa) := rfl
theorem t67 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n67.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n67.eval (envIS s a sa ssa) := rfl
theorem t68 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n68.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n68.eval (envIS s a sa ssa) := rfl
theorem t97 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n97.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n69.eval (envIS s a sa ssa) := rfl
theorem t98 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n98.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n70.eval (envIS s a sa ssa) := rfl
theorem t99 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n99.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n71.eval (envIS s a sa ssa) := rfl
theorem t100 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n100.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n72.eval (envIS s a sa ssa) := rfl
theorem t101 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n101.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n73.eval (envIS s a sa ssa) := rfl
theorem t102 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n102.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n74.eval (envIS s a sa ssa) := rfl
theorem t103 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n103.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n75.eval (envIS s a sa ssa) := rfl
theorem t104 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n104.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n76.eval (envIS s a sa ssa) := rfl
theorem t105 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n105.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n77.eval (envIS s a sa ssa) := rfl
theorem t106 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n106.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n78.eval (envIS s a sa ssa) := rfl
theorem t107 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n107.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n79.eval (envIS s a sa ssa) := rfl
theorem t108 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n108.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n80.eval (envIS s a sa ssa) := rfl
theorem t109 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n109.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n81.eval (envIS s a sa ssa) := rfl
theorem t110 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n110.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n82.eval (envIS s a sa ssa) := rfl
theorem t111 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n111.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n83.eval (envIS s a sa ssa) := rfl
theorem t112 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n112.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n84.eval (envIS s a sa ssa) := rfl
theorem t113 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n113.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n85.eval (envIS s a sa ssa) := rfl
theorem t114 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n114.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n86.eval (envIS s a sa ssa) := rfl
theorem t115 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n115.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n87.eval (envIS s a sa ssa) := rfl
theorem t116 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n116.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n88.eval (envIS s a sa ssa) := rfl
theorem t117 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n117.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n89.eval (envIS s a sa ssa) := rfl
theorem t118 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n118.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n90.eval (envIS s a sa ssa) := rfl
theorem t125 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n125.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n91.eval (envIS s a sa ssa) := rfl
theorem t126 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n126.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n92.eval (envIS s a sa ssa) := rfl
theorem t127 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n127.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n93.eval (envIS s a sa ssa) := rfl
theorem t128 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n128.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n94.eval (envIS s a sa ssa) := rfl
theorem t135 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n135.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n95.eval (envIS s a sa ssa) := rfl
theorem t136 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n136.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n96.eval (envIS s a sa ssa) := rfl
theorem t137 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n137.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n97.eval (envIS s a sa ssa) := rfl
theorem t138 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n138.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n98.eval (envIS s a sa ssa) := rfl
theorem u69 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n69.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n55.eval (envIS s b sb ssb) := rfl
theorem u70 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n70.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n56.eval (envIS s b sb ssb) := rfl
theorem u71 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n71.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n57.eval (envIS s b sb ssb) := rfl
theorem u72 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n72.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n58.eval (envIS s b sb ssb) := rfl
theorem u73 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n73.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n59.eval (envIS s b sb ssb) := rfl
theorem u74 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n74.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n60.eval (envIS s b sb ssb) := rfl
theorem u75 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n75.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n61.eval (envIS s b sb ssb) := rfl
theorem u76 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n76.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n62.eval (envIS s b sb ssb) := rfl
theorem u77 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n77.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n63.eval (envIS s b sb ssb) := rfl
theorem u78 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n78.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n64.eval (envIS s b sb ssb) := rfl
theorem u79 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n79.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n65.eval (envIS s b sb ssb) := rfl
theorem u80 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n80.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n66.eval (envIS s b sb ssb) := rfl
theorem u81 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n81.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n67.eval (envIS s b sb ssb) := rfl
theorem u82 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n82.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n68.eval (envIS s b sb ssb) := rfl
theorem u119 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n119.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n88.eval (envIS s b sb ssb) := rfl
theorem u120 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n120.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n89.eval (envIS s b sb ssb) := rfl
theorem u121 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n121.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n90.eval (envIS s b sb ssb) := rfl
theorem u129 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n129.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n92.eval (envIS s b sb ssb) := rfl
theorem u130 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n130.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n93.eval (envIS s b sb ssb) := rfl
theorem u131 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n131.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n94.eval (envIS s b sb ssb) := rfl
theorem u139 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n139.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n96.eval (envIS s b sb ssb) := rfl
theorem u140 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n140.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n97.eval (envIS s b sb ssb) := rfl
theorem u141 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n141.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n98.eval (envIS s b sb ssb) := rfl
theorem v83 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n83.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n55.eval (envIS s c sc ssc) := rfl
theorem v84 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n84.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n56.eval (envIS s c sc ssc) := rfl
theorem v85 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n85.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n57.eval (envIS s c sc ssc) := rfl
theorem v86 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n86.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n58.eval (envIS s c sc ssc) := rfl
theorem v87 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n87.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n59.eval (envIS s c sc ssc) := rfl
theorem v88 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n88.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n60.eval (envIS s c sc ssc) := rfl
theorem v89 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n89.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n61.eval (envIS s c sc ssc) := rfl
theorem v90 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n90.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n62.eval (envIS s c sc ssc) := rfl
theorem v91 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n91.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n63.eval (envIS s c sc ssc) := rfl
theorem v92 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n92.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n64.eval (envIS s c sc ssc) := rfl
theorem v93 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n93.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n65.eval (envIS s c sc ssc) := rfl
theorem v94 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n94.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n66.eval (envIS s c sc ssc) := rfl
theorem v95 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n95.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n67.eval (envIS s c sc ssc) := rfl
theorem v96 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n96.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n68.eval (envIS s c sc ssc) := rfl
theorem v122 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n122.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n88.eval (envIS s c sc ssc) := rfl
theorem v123 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n123.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n89.eval (envIS s c sc ssc) := rfl
theorem v124 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n124.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n90.eval (envIS s c sc ssc) := rfl
theorem v132 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n132.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n92.eval (envIS s c sc ssc) := rfl
theorem v133 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n133.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n93.eval (envIS s c sc ssc) := rfl
theorem v134 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n134.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n94.eval (envIS s c sc ssc) := rfl
theorem v142 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n142.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n96.eval (envIS s c sc ssc) := rfl
theorem v143 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n143.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n97.eval (envIS s c sc ssc) := rfl
theorem v144 (s : Sh) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n144.eval (envI3 s a sa ssa b sb ssb c sc ssc) = F32S.N.n98.eval (envIS s c sc ssc) := rfl

theorem e6 {s : Sh} (h : PreT s) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n6.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (if s.T ≤ s.t then 1 else 0) :=
  (t6 s a sa ssa b sb ssb c sc ssc).trans (F32S.e6 h a sa ssa)
theorem e26 {s : Sh} (h : PreT s) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n26.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (s.q) :=
  (t26 s a sa ssa b sb ssb c sc ssc).trans (F32S.e26 h a sa ssa)
theorem e39 {s : Sh} (h : PreW s) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n39.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (4 * s.r) :=
  (t39 s a sa ssa b sb ssb c sc ssc).trans (F32S.e39 h a sa ssa)
theorem e45 {s : Sh} (h : PreW s) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n45.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (if s.n < 4 * s.r + 4 then 1 else 0) :=
  (t45 s a sa ssa b sb ssb c sc ssc).trans (F32S.e45 h a sa ssa)
theorem e47 {s : Sh} (h : PreW s) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n47.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (s.P + 16 * s.r) :=
  (t47 s a sa ssa b sb ssb c sc ssc).trans (F32S.e47 h a sa ssa)
theorem e51 {s : Sh} (h : PreW s) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n51.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (s.P + 16 * s.r) :=
  (t51 s a sa ssa b sb ssb c sc ssc).trans (F32S.e51 h a sa ssa)
theorem e52 {s : Sh} (h : PreW s) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n52.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some ((s.P + 16 * s.r) + 4) :=
  (t52 s a sa ssa b sb ssb c sc ssc).trans (F32S.e52 h a sa ssa)
theorem e53 {s : Sh} (h : PreW s) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n53.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some ((s.P + 16 * s.r) + 8) :=
  (t53 s a sa ssa b sb ssb c sc ssc).trans (F32S.e53 h a sa ssa)
theorem e54 {s : Sh} (h : PreW s) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n54.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some ((s.P + 16 * s.r) + 12) :=
  (t54 s a sa ssa b sb ssb c sc ssc).trans (F32S.e54 h a sa ssa)
theorem e98 {s : Sh} (h : PreW s) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n98.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (if s.n ≤ 4 * s.r then 1 else 0) :=
  (t98 s a sa ssa b sb ssb c sc ssc).trans (F32S.e70 h a sa ssa)
theorem e103 {s : Sh} (h : PreW s) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n103.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (if s.n ≤ 4 * s.r + 1 then 1 else 0) :=
  (t103 s a sa ssa b sb ssb c sc ssc).trans (F32S.e75 h a sa ssa)
theorem e108 {s : Sh} (h : PreW s) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n108.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (if s.n ≤ 4 * s.r + 2 then 1 else 0) :=
  (t108 s a sa ssa b sb ssb c sc ssc).trans (F32S.e80 h a sa ssa)
theorem e114 {s : Sh} (h : PreW s) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n114.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (if s.n ≤ 4 * s.r + 3 then 1 else 0) :=
  (t114 s a sa ssa b sb ssb c sc ssc).trans (F32S.e86 h a sa ssa)
theorem e115 {s : Sh} (h : PreW s) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n115.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some ((s.P + 16 * s.r) + 4) :=
  (t115 s a sa ssa b sb ssb c sc ssc).trans (F32S.e87 h a sa ssa)
theorem e125 {s : Sh} (h : PreW s) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n125.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some ((s.P + 16 * s.r) + 8) :=
  (t125 s a sa ssa b sb ssb c sc ssc).trans (F32S.e91 h a sa ssa)
theorem e135 {s : Sh} (h : PreW s) (a sa ssa b sb ssb c sc ssc : ℤ) : N.n135.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some ((s.P + 16 * s.r) + 12) :=
  (t135 s a sa ssa b sb ssb c sc ssc).trans (F32S.e95 h a sa ssa)

theorem e64 {s : Sh} (h : PreW s) {a sa ssa b sb ssb c sc ssc : ℤ} (hs : PreS3 s a sa ssa b sb ssb c sc ssc) :
    N.n64.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (Sh.AS s a sa + 4 * ((4 * s.r) * ssa)) :=
  (t64 s a sa ssa b sb ssb c sc ssc).trans (F32S.e64 h hs.1)
theorem e66 {s : Sh} (h : PreW s) {a sa ssa b sb ssb c sc ssc : ℤ} (hs : PreS3 s a sa ssa b sb ssb c sc ssc) :
    N.n66.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (Sh.AS s a sa + 4 * ((4 * s.r + 1) * ssa)) :=
  (t66 s a sa ssa b sb ssb c sc ssc).trans (F32S.e66 h hs.1)
theorem e67 {s : Sh} (h : PreW s) {a sa ssa b sb ssb c sc ssc : ℤ} (hs : PreS3 s a sa ssa b sb ssb c sc ssc) :
    N.n67.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (Sh.AS s a sa + 4 * ((4 * s.r + 2) * ssa)) :=
  (t67 s a sa ssa b sb ssb c sc ssc).trans (F32S.e67 h hs.1)
theorem e68 {s : Sh} (h : PreW s) {a sa ssa b sb ssb c sc ssc : ℤ} (hs : PreS3 s a sa ssa b sb ssb c sc ssc) :
    N.n68.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (Sh.AS s a sa + 4 * ((4 * s.r + 3) * ssa)) :=
  (t68 s a sa ssa b sb ssb c sc ssc).trans (F32S.e68 h hs.1)
theorem e118 {s : Sh} (h : PreW s) {a sa ssa b sb ssb c sc ssc : ℤ} (hs : PreS3 s a sa ssa b sb ssb c sc ssc) :
    N.n118.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (Sh.AS s a sa + 4 * ((4 * s.r + 1) * ssa)) :=
  (t118 s a sa ssa b sb ssb c sc ssc).trans (F32S.e90 h hs.1)
theorem e128 {s : Sh} (h : PreW s) {a sa ssa b sb ssb c sc ssc : ℤ} (hs : PreS3 s a sa ssa b sb ssb c sc ssc) :
    N.n128.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (Sh.AS s a sa + 4 * ((4 * s.r + 2) * ssa)) :=
  (t128 s a sa ssa b sb ssb c sc ssc).trans (F32S.e94 h hs.1)
theorem e138 {s : Sh} (h : PreW s) {a sa ssa b sb ssb c sc ssc : ℤ} (hs : PreS3 s a sa ssa b sb ssb c sc ssc) :
    N.n138.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (Sh.AS s a sa + 4 * ((4 * s.r + 3) * ssa)) :=
  (t138 s a sa ssa b sb ssb c sc ssc).trans (F32S.e98 h hs.1)
theorem e78 {s : Sh} (h : PreW s) {a sa ssa b sb ssb c sc ssc : ℤ} (hs : PreS3 s a sa ssa b sb ssb c sc ssc) :
    N.n78.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (Sh.AS s b sb + 4 * ((4 * s.r) * ssb)) :=
  (u78 s a sa ssa b sb ssb c sc ssc).trans (F32S.e64 h hs.2.1)
theorem e80 {s : Sh} (h : PreW s) {a sa ssa b sb ssb c sc ssc : ℤ} (hs : PreS3 s a sa ssa b sb ssb c sc ssc) :
    N.n80.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (Sh.AS s b sb + 4 * ((4 * s.r + 1) * ssb)) :=
  (u80 s a sa ssa b sb ssb c sc ssc).trans (F32S.e66 h hs.2.1)
theorem e81 {s : Sh} (h : PreW s) {a sa ssa b sb ssb c sc ssc : ℤ} (hs : PreS3 s a sa ssa b sb ssb c sc ssc) :
    N.n81.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (Sh.AS s b sb + 4 * ((4 * s.r + 2) * ssb)) :=
  (u81 s a sa ssa b sb ssb c sc ssc).trans (F32S.e67 h hs.2.1)
theorem e82 {s : Sh} (h : PreW s) {a sa ssa b sb ssb c sc ssc : ℤ} (hs : PreS3 s a sa ssa b sb ssb c sc ssc) :
    N.n82.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (Sh.AS s b sb + 4 * ((4 * s.r + 3) * ssb)) :=
  (u82 s a sa ssa b sb ssb c sc ssc).trans (F32S.e68 h hs.2.1)
theorem e121 {s : Sh} (h : PreW s) {a sa ssa b sb ssb c sc ssc : ℤ} (hs : PreS3 s a sa ssa b sb ssb c sc ssc) :
    N.n121.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (Sh.AS s b sb + 4 * ((4 * s.r + 1) * ssb)) :=
  (u121 s a sa ssa b sb ssb c sc ssc).trans (F32S.e90 h hs.2.1)
theorem e131 {s : Sh} (h : PreW s) {a sa ssa b sb ssb c sc ssc : ℤ} (hs : PreS3 s a sa ssa b sb ssb c sc ssc) :
    N.n131.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (Sh.AS s b sb + 4 * ((4 * s.r + 2) * ssb)) :=
  (u131 s a sa ssa b sb ssb c sc ssc).trans (F32S.e94 h hs.2.1)
theorem e141 {s : Sh} (h : PreW s) {a sa ssa b sb ssb c sc ssc : ℤ} (hs : PreS3 s a sa ssa b sb ssb c sc ssc) :
    N.n141.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (Sh.AS s b sb + 4 * ((4 * s.r + 3) * ssb)) :=
  (u141 s a sa ssa b sb ssb c sc ssc).trans (F32S.e98 h hs.2.1)
theorem e92 {s : Sh} (h : PreW s) {a sa ssa b sb ssb c sc ssc : ℤ} (hs : PreS3 s a sa ssa b sb ssb c sc ssc) :
    N.n92.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (Sh.AS s c sc + 4 * ((4 * s.r) * ssc)) :=
  (v92 s a sa ssa b sb ssb c sc ssc).trans (F32S.e64 h hs.2.2)
theorem e94 {s : Sh} (h : PreW s) {a sa ssa b sb ssb c sc ssc : ℤ} (hs : PreS3 s a sa ssa b sb ssb c sc ssc) :
    N.n94.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (Sh.AS s c sc + 4 * ((4 * s.r + 1) * ssc)) :=
  (v94 s a sa ssa b sb ssb c sc ssc).trans (F32S.e66 h hs.2.2)
theorem e95 {s : Sh} (h : PreW s) {a sa ssa b sb ssb c sc ssc : ℤ} (hs : PreS3 s a sa ssa b sb ssb c sc ssc) :
    N.n95.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (Sh.AS s c sc + 4 * ((4 * s.r + 2) * ssc)) :=
  (v95 s a sa ssa b sb ssb c sc ssc).trans (F32S.e67 h hs.2.2)
theorem e96 {s : Sh} (h : PreW s) {a sa ssa b sb ssb c sc ssc : ℤ} (hs : PreS3 s a sa ssa b sb ssb c sc ssc) :
    N.n96.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (Sh.AS s c sc + 4 * ((4 * s.r + 3) * ssc)) :=
  (v96 s a sa ssa b sb ssb c sc ssc).trans (F32S.e68 h hs.2.2)
theorem e124 {s : Sh} (h : PreW s) {a sa ssa b sb ssb c sc ssc : ℤ} (hs : PreS3 s a sa ssa b sb ssb c sc ssc) :
    N.n124.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (Sh.AS s c sc + 4 * ((4 * s.r + 1) * ssc)) :=
  (v124 s a sa ssa b sb ssb c sc ssc).trans (F32S.e90 h hs.2.2)
theorem e134 {s : Sh} (h : PreW s) {a sa ssa b sb ssb c sc ssc : ℤ} (hs : PreS3 s a sa ssa b sb ssb c sc ssc) :
    N.n134.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (Sh.AS s c sc + 4 * ((4 * s.r + 2) * ssc)) :=
  (v134 s a sa ssa b sb ssb c sc ssc).trans (F32S.e94 h hs.2.2)
theorem e144 {s : Sh} (h : PreW s) {a sa ssa b sb ssb c sc ssc : ℤ} (hs : PreS3 s a sa ssa b sb ssb c sc ssc) :
    N.n144.eval (envI3 s a sa ssa b sb ssb c sc ssc) = some (Sh.AS s c sc + 4 * ((4 * s.r + 3) * ssc)) :=
  (v144 s a sa ssa b sb ssb c sc ssc).trans (F32S.e98 h hs.2.2)

end Sol.F32S3
