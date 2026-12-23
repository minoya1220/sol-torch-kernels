import Sol.B16MNodes
import Sol.AddSymEval
import Sol.UsBEval

/-! # Address facts for the 16-bit two-input kernel with a contiguous first input and a strided second

As `F32MEval.lean` for 16-bit elements: the output addresses, guards and first input's reads are terms of
the contiguous 16-bit two-input kernel (`AddSymEval.lean`), with the first input's pointer and row stride
from the shape (`t`, `rfl`); the second input's reads are terms of the strided 16-bit one-input kernel
(`UsBEval.lean`) under the second input's pointer, row stride and element step (`u`, `rfl`). -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.B16M
open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P Sh.A PreT PreW qW rFacts ptrFacts envI)
open Sol.UsB (envIS PreS Sh.AS)

/-- The kernel's integer valuation: the first input and the output from the shape, the second input's
pointer, row stride and element step from the arguments. -/
def envIM (s : Sh) (b sb ssb : ℤ) : Var → Option ℤ
  | .tid => some s.tid
  | .sreg .ctaidX => some s.cx
  | .param 0 .w64 => some s.a
  | .param 8 .w64 => some b
  | .param 16 .w64 => some s.o
  | .param 24 .w32 => some s.n
  | .param 28 .w32 => some s.W
  | .param 32 .w32 => some s.T
  | .param 40 .w32 => some s.sa
  | .param 44 .w32 => some sb
  | .param 48 .w32 => some s.so
  | .param 52 .w32 => some ssb
  | _ => none
theorem t0 (s : Sh) (b sb ssb : ℤ) : N.n0.eval (envIM s b sb ssb) = AddSym.N.n0.eval (envI s) := rfl
theorem t1 (s : Sh) (b sb ssb : ℤ) : N.n1.eval (envIM s b sb ssb) = AddSym.N.n1.eval (envI s) := rfl
theorem t2 (s : Sh) (b sb ssb : ℤ) : N.n2.eval (envIM s b sb ssb) = AddSym.N.n2.eval (envI s) := rfl
theorem t3 (s : Sh) (b sb ssb : ℤ) : N.n3.eval (envIM s b sb ssb) = AddSym.N.n3.eval (envI s) := rfl
theorem t4 (s : Sh) (b sb ssb : ℤ) : N.n4.eval (envIM s b sb ssb) = AddSym.N.n4.eval (envI s) := rfl
theorem t5 (s : Sh) (b sb ssb : ℤ) : N.n5.eval (envIM s b sb ssb) = AddSym.N.n5.eval (envI s) := rfl
theorem t6 (s : Sh) (b sb ssb : ℤ) : N.n6.eval (envIM s b sb ssb) = AddSym.N.n6.eval (envI s) := rfl
theorem t7 (s : Sh) (b sb ssb : ℤ) : N.n7.eval (envIM s b sb ssb) = AddSym.N.n7.eval (envI s) := rfl
theorem t8 (s : Sh) (b sb ssb : ℤ) : N.n8.eval (envIM s b sb ssb) = AddSym.N.n8.eval (envI s) := rfl
theorem t9 (s : Sh) (b sb ssb : ℤ) : N.n9.eval (envIM s b sb ssb) = AddSym.N.n9.eval (envI s) := rfl
theorem t10 (s : Sh) (b sb ssb : ℤ) : N.n10.eval (envIM s b sb ssb) = AddSym.N.n10.eval (envI s) := rfl
theorem t11 (s : Sh) (b sb ssb : ℤ) : N.n11.eval (envIM s b sb ssb) = AddSym.N.n11.eval (envI s) := rfl
theorem t12 (s : Sh) (b sb ssb : ℤ) : N.n12.eval (envIM s b sb ssb) = AddSym.N.n12.eval (envI s) := rfl
theorem t13 (s : Sh) (b sb ssb : ℤ) : N.n13.eval (envIM s b sb ssb) = AddSym.N.n13.eval (envI s) := rfl
theorem t14 (s : Sh) (b sb ssb : ℤ) : N.n14.eval (envIM s b sb ssb) = AddSym.N.n14.eval (envI s) := rfl
theorem t15 (s : Sh) (b sb ssb : ℤ) : N.n15.eval (envIM s b sb ssb) = AddSym.N.n15.eval (envI s) := rfl
theorem t16 (s : Sh) (b sb ssb : ℤ) : N.n16.eval (envIM s b sb ssb) = AddSym.N.n16.eval (envI s) := rfl
theorem t17 (s : Sh) (b sb ssb : ℤ) : N.n17.eval (envIM s b sb ssb) = AddSym.N.n17.eval (envI s) := rfl
theorem t18 (s : Sh) (b sb ssb : ℤ) : N.n18.eval (envIM s b sb ssb) = AddSym.N.n18.eval (envI s) := rfl
theorem t19 (s : Sh) (b sb ssb : ℤ) : N.n19.eval (envIM s b sb ssb) = AddSym.N.n19.eval (envI s) := rfl
theorem t20 (s : Sh) (b sb ssb : ℤ) : N.n20.eval (envIM s b sb ssb) = AddSym.N.n20.eval (envI s) := rfl
theorem t21 (s : Sh) (b sb ssb : ℤ) : N.n21.eval (envIM s b sb ssb) = AddSym.N.n21.eval (envI s) := rfl
theorem t22 (s : Sh) (b sb ssb : ℤ) : N.n22.eval (envIM s b sb ssb) = AddSym.N.n22.eval (envI s) := rfl
theorem t23 (s : Sh) (b sb ssb : ℤ) : N.n23.eval (envIM s b sb ssb) = AddSym.N.n23.eval (envI s) := rfl
theorem t24 (s : Sh) (b sb ssb : ℤ) : N.n24.eval (envIM s b sb ssb) = AddSym.N.n24.eval (envI s) := rfl
theorem t25 (s : Sh) (b sb ssb : ℤ) : N.n25.eval (envIM s b sb ssb) = AddSym.N.n25.eval (envI s) := rfl
theorem t26 (s : Sh) (b sb ssb : ℤ) : N.n26.eval (envIM s b sb ssb) = AddSym.N.n26.eval (envI s) := rfl
theorem t27 (s : Sh) (b sb ssb : ℤ) : N.n27.eval (envIM s b sb ssb) = AddSym.N.n27.eval (envI s) := rfl
theorem t28 (s : Sh) (b sb ssb : ℤ) : N.n28.eval (envIM s b sb ssb) = AddSym.N.n28.eval (envI s) := rfl
theorem t29 (s : Sh) (b sb ssb : ℤ) : N.n29.eval (envIM s b sb ssb) = AddSym.N.n29.eval (envI s) := rfl
theorem t30 (s : Sh) (b sb ssb : ℤ) : N.n30.eval (envIM s b sb ssb) = AddSym.N.n30.eval (envI s) := rfl
theorem t31 (s : Sh) (b sb ssb : ℤ) : N.n31.eval (envIM s b sb ssb) = AddSym.N.n31.eval (envI s) := rfl
theorem t32 (s : Sh) (b sb ssb : ℤ) : N.n32.eval (envIM s b sb ssb) = AddSym.N.n32.eval (envI s) := rfl
theorem t33 (s : Sh) (b sb ssb : ℤ) : N.n33.eval (envIM s b sb ssb) = AddSym.N.n33.eval (envI s) := rfl
theorem t34 (s : Sh) (b sb ssb : ℤ) : N.n34.eval (envIM s b sb ssb) = AddSym.N.n34.eval (envI s) := rfl
theorem t35 (s : Sh) (b sb ssb : ℤ) : N.n35.eval (envIM s b sb ssb) = AddSym.N.n35.eval (envI s) := rfl
theorem t36 (s : Sh) (b sb ssb : ℤ) : N.n36.eval (envIM s b sb ssb) = AddSym.N.n36.eval (envI s) := rfl
theorem t37 (s : Sh) (b sb ssb : ℤ) : N.n37.eval (envIM s b sb ssb) = AddSym.N.n37.eval (envI s) := rfl
theorem t38 (s : Sh) (b sb ssb : ℤ) : N.n38.eval (envIM s b sb ssb) = AddSym.N.n38.eval (envI s) := rfl
theorem t39 (s : Sh) (b sb ssb : ℤ) : N.n39.eval (envIM s b sb ssb) = AddSym.N.n39.eval (envI s) := rfl
theorem t40 (s : Sh) (b sb ssb : ℤ) : N.n40.eval (envIM s b sb ssb) = AddSym.N.n40.eval (envI s) := rfl
theorem t41 (s : Sh) (b sb ssb : ℤ) : N.n41.eval (envIM s b sb ssb) = AddSym.N.n41.eval (envI s) := rfl
theorem t42 (s : Sh) (b sb ssb : ℤ) : N.n42.eval (envIM s b sb ssb) = AddSym.N.n42.eval (envI s) := rfl
theorem t43 (s : Sh) (b sb ssb : ℤ) : N.n43.eval (envIM s b sb ssb) = AddSym.N.n43.eval (envI s) := rfl
theorem t44 (s : Sh) (b sb ssb : ℤ) : N.n44.eval (envIM s b sb ssb) = AddSym.N.n44.eval (envI s) := rfl
theorem t45 (s : Sh) (b sb ssb : ℤ) : N.n45.eval (envIM s b sb ssb) = AddSym.N.n45.eval (envI s) := rfl
theorem t46 (s : Sh) (b sb ssb : ℤ) : N.n46.eval (envIM s b sb ssb) = AddSym.N.n46.eval (envI s) := rfl
theorem t47 (s : Sh) (b sb ssb : ℤ) : N.n47.eval (envIM s b sb ssb) = AddSym.N.n47.eval (envI s) := rfl
theorem t48 (s : Sh) (b sb ssb : ℤ) : N.n48.eval (envIM s b sb ssb) = AddSym.N.n48.eval (envI s) := rfl
theorem t49 (s : Sh) (b sb ssb : ℤ) : N.n49.eval (envIM s b sb ssb) = AddSym.N.n49.eval (envI s) := rfl
theorem t50 (s : Sh) (b sb ssb : ℤ) : N.n50.eval (envIM s b sb ssb) = AddSym.N.n50.eval (envI s) := rfl
theorem t51 (s : Sh) (b sb ssb : ℤ) : N.n51.eval (envIM s b sb ssb) = AddSym.N.n51.eval (envI s) := rfl
theorem t52 (s : Sh) (b sb ssb : ℤ) : N.n52.eval (envIM s b sb ssb) = AddSym.N.n52.eval (envI s) := rfl
theorem t53 (s : Sh) (b sb ssb : ℤ) : N.n53.eval (envIM s b sb ssb) = AddSym.N.n53.eval (envI s) := rfl
theorem t54 (s : Sh) (b sb ssb : ℤ) : N.n54.eval (envIM s b sb ssb) = AddSym.N.n54.eval (envI s) := rfl
theorem t55 (s : Sh) (b sb ssb : ℤ) : N.n55.eval (envIM s b sb ssb) = AddSym.N.n55.eval (envI s) := rfl
theorem t56 (s : Sh) (b sb ssb : ℤ) : N.n56.eval (envIM s b sb ssb) = AddSym.N.n56.eval (envI s) := rfl
theorem t57 (s : Sh) (b sb ssb : ℤ) : N.n57.eval (envIM s b sb ssb) = AddSym.N.n57.eval (envI s) := rfl
theorem t58 (s : Sh) (b sb ssb : ℤ) : N.n58.eval (envIM s b sb ssb) = AddSym.N.n66.eval (envI s) := rfl
theorem t59 (s : Sh) (b sb ssb : ℤ) : N.n59.eval (envIM s b sb ssb) = AddSym.N.n67.eval (envI s) := rfl
theorem t60 (s : Sh) (b sb ssb : ℤ) : N.n60.eval (envIM s b sb ssb) = AddSym.N.n68.eval (envI s) := rfl
theorem t61 (s : Sh) (b sb ssb : ℤ) : N.n61.eval (envIM s b sb ssb) = AddSym.N.n69.eval (envI s) := rfl
theorem t62 (s : Sh) (b sb ssb : ℤ) : N.n62.eval (envIM s b sb ssb) = AddSym.N.n70.eval (envI s) := rfl
theorem t63 (s : Sh) (b sb ssb : ℤ) : N.n63.eval (envIM s b sb ssb) = AddSym.N.n71.eval (envI s) := rfl
theorem t64 (s : Sh) (b sb ssb : ℤ) : N.n64.eval (envIM s b sb ssb) = AddSym.N.n72.eval (envI s) := rfl
theorem t65 (s : Sh) (b sb ssb : ℤ) : N.n65.eval (envIM s b sb ssb) = AddSym.N.n73.eval (envI s) := rfl
theorem t66 (s : Sh) (b sb ssb : ℤ) : N.n66.eval (envIM s b sb ssb) = AddSym.N.n74.eval (envI s) := rfl
theorem t67 (s : Sh) (b sb ssb : ℤ) : N.n67.eval (envIM s b sb ssb) = AddSym.N.n75.eval (envI s) := rfl
theorem t68 (s : Sh) (b sb ssb : ℤ) : N.n68.eval (envIM s b sb ssb) = AddSym.N.n76.eval (envI s) := rfl
theorem t69 (s : Sh) (b sb ssb : ℤ) : N.n69.eval (envIM s b sb ssb) = AddSym.N.n77.eval (envI s) := rfl
theorem t88 (s : Sh) (b sb ssb : ℤ) : N.n88.eval (envIM s b sb ssb) = AddSym.N.n81.eval (envI s) := rfl
theorem t89 (s : Sh) (b sb ssb : ℤ) : N.n89.eval (envIM s b sb ssb) = AddSym.N.n82.eval (envI s) := rfl
theorem t90 (s : Sh) (b sb ssb : ℤ) : N.n90.eval (envIM s b sb ssb) = AddSym.N.n83.eval (envI s) := rfl
theorem t91 (s : Sh) (b sb ssb : ℤ) : N.n91.eval (envIM s b sb ssb) = AddSym.N.n84.eval (envI s) := rfl
theorem t92 (s : Sh) (b sb ssb : ℤ) : N.n92.eval (envIM s b sb ssb) = AddSym.N.n85.eval (envI s) := rfl
theorem t93 (s : Sh) (b sb ssb : ℤ) : N.n93.eval (envIM s b sb ssb) = AddSym.N.n86.eval (envI s) := rfl
theorem t94 (s : Sh) (b sb ssb : ℤ) : N.n94.eval (envIM s b sb ssb) = AddSym.N.n87.eval (envI s) := rfl
theorem t95 (s : Sh) (b sb ssb : ℤ) : N.n95.eval (envIM s b sb ssb) = AddSym.N.n88.eval (envI s) := rfl
theorem t96 (s : Sh) (b sb ssb : ℤ) : N.n96.eval (envIM s b sb ssb) = AddSym.N.n89.eval (envI s) := rfl
theorem t97 (s : Sh) (b sb ssb : ℤ) : N.n97.eval (envIM s b sb ssb) = AddSym.N.n90.eval (envI s) := rfl
theorem t98 (s : Sh) (b sb ssb : ℤ) : N.n98.eval (envIM s b sb ssb) = AddSym.N.n91.eval (envI s) := rfl
theorem t99 (s : Sh) (b sb ssb : ℤ) : N.n99.eval (envIM s b sb ssb) = AddSym.N.n92.eval (envI s) := rfl
theorem t100 (s : Sh) (b sb ssb : ℤ) : N.n100.eval (envIM s b sb ssb) = AddSym.N.n93.eval (envI s) := rfl
theorem t101 (s : Sh) (b sb ssb : ℤ) : N.n101.eval (envIM s b sb ssb) = AddSym.N.n94.eval (envI s) := rfl
theorem t102 (s : Sh) (b sb ssb : ℤ) : N.n102.eval (envIM s b sb ssb) = AddSym.N.n95.eval (envI s) := rfl
theorem t103 (s : Sh) (b sb ssb : ℤ) : N.n103.eval (envIM s b sb ssb) = AddSym.N.n96.eval (envI s) := rfl
theorem t104 (s : Sh) (b sb ssb : ℤ) : N.n104.eval (envIM s b sb ssb) = AddSym.N.n97.eval (envI s) := rfl
theorem t105 (s : Sh) (b sb ssb : ℤ) : N.n105.eval (envIM s b sb ssb) = AddSym.N.n98.eval (envI s) := rfl
theorem t106 (s : Sh) (b sb ssb : ℤ) : N.n106.eval (envIM s b sb ssb) = AddSym.N.n99.eval (envI s) := rfl
theorem t107 (s : Sh) (b sb ssb : ℤ) : N.n107.eval (envIM s b sb ssb) = AddSym.N.n100.eval (envI s) := rfl
theorem t108 (s : Sh) (b sb ssb : ℤ) : N.n108.eval (envIM s b sb ssb) = AddSym.N.n101.eval (envI s) := rfl
theorem t109 (s : Sh) (b sb ssb : ℤ) : N.n109.eval (envIM s b sb ssb) = AddSym.N.n102.eval (envI s) := rfl
theorem t110 (s : Sh) (b sb ssb : ℤ) : N.n110.eval (envIM s b sb ssb) = AddSym.N.n103.eval (envI s) := rfl
theorem t111 (s : Sh) (b sb ssb : ℤ) : N.n111.eval (envIM s b sb ssb) = AddSym.N.n104.eval (envI s) := rfl
theorem t112 (s : Sh) (b sb ssb : ℤ) : N.n112.eval (envIM s b sb ssb) = AddSym.N.n105.eval (envI s) := rfl
theorem t113 (s : Sh) (b sb ssb : ℤ) : N.n113.eval (envIM s b sb ssb) = AddSym.N.n106.eval (envI s) := rfl
theorem t114 (s : Sh) (b sb ssb : ℤ) : N.n114.eval (envIM s b sb ssb) = AddSym.N.n107.eval (envI s) := rfl
theorem t115 (s : Sh) (b sb ssb : ℤ) : N.n115.eval (envIM s b sb ssb) = AddSym.N.n108.eval (envI s) := rfl
theorem t116 (s : Sh) (b sb ssb : ℤ) : N.n116.eval (envIM s b sb ssb) = AddSym.N.n109.eval (envI s) := rfl
theorem t117 (s : Sh) (b sb ssb : ℤ) : N.n117.eval (envIM s b sb ssb) = AddSym.N.n110.eval (envI s) := rfl
theorem t118 (s : Sh) (b sb ssb : ℤ) : N.n118.eval (envIM s b sb ssb) = AddSym.N.n111.eval (envI s) := rfl
theorem t119 (s : Sh) (b sb ssb : ℤ) : N.n119.eval (envIM s b sb ssb) = AddSym.N.n112.eval (envI s) := rfl
theorem t120 (s : Sh) (b sb ssb : ℤ) : N.n120.eval (envIM s b sb ssb) = AddSym.N.n113.eval (envI s) := rfl
theorem t121 (s : Sh) (b sb ssb : ℤ) : N.n121.eval (envIM s b sb ssb) = AddSym.N.n114.eval (envI s) := rfl
theorem t122 (s : Sh) (b sb ssb : ℤ) : N.n122.eval (envIM s b sb ssb) = AddSym.N.n115.eval (envI s) := rfl
theorem t123 (s : Sh) (b sb ssb : ℤ) : N.n123.eval (envIM s b sb ssb) = AddSym.N.n116.eval (envI s) := rfl
theorem t124 (s : Sh) (b sb ssb : ℤ) : N.n124.eval (envIM s b sb ssb) = AddSym.N.n117.eval (envI s) := rfl
theorem t125 (s : Sh) (b sb ssb : ℤ) : N.n125.eval (envIM s b sb ssb) = AddSym.N.n118.eval (envI s) := rfl
theorem t126 (s : Sh) (b sb ssb : ℤ) : N.n126.eval (envIM s b sb ssb) = AddSym.N.n119.eval (envI s) := rfl
theorem t127 (s : Sh) (b sb ssb : ℤ) : N.n127.eval (envIM s b sb ssb) = AddSym.N.n120.eval (envI s) := rfl
theorem t128 (s : Sh) (b sb ssb : ℤ) : N.n128.eval (envIM s b sb ssb) = AddSym.N.n121.eval (envI s) := rfl
theorem t129 (s : Sh) (b sb ssb : ℤ) : N.n129.eval (envIM s b sb ssb) = AddSym.N.n122.eval (envI s) := rfl
theorem t133 (s : Sh) (b sb ssb : ℤ) : N.n133.eval (envIM s b sb ssb) = AddSym.N.n124.eval (envI s) := rfl
theorem t137 (s : Sh) (b sb ssb : ℤ) : N.n137.eval (envIM s b sb ssb) = AddSym.N.n125.eval (envI s) := rfl
theorem t138 (s : Sh) (b sb ssb : ℤ) : N.n138.eval (envIM s b sb ssb) = AddSym.N.n126.eval (envI s) := rfl
theorem t142 (s : Sh) (b sb ssb : ℤ) : N.n142.eval (envIM s b sb ssb) = AddSym.N.n128.eval (envI s) := rfl
theorem t146 (s : Sh) (b sb ssb : ℤ) : N.n146.eval (envIM s b sb ssb) = AddSym.N.n129.eval (envI s) := rfl
theorem t147 (s : Sh) (b sb ssb : ℤ) : N.n147.eval (envIM s b sb ssb) = AddSym.N.n130.eval (envI s) := rfl
theorem t148 (s : Sh) (b sb ssb : ℤ) : N.n148.eval (envIM s b sb ssb) = AddSym.N.n131.eval (envI s) := rfl
theorem t152 (s : Sh) (b sb ssb : ℤ) : N.n152.eval (envIM s b sb ssb) = AddSym.N.n133.eval (envI s) := rfl
theorem u70 (s : Sh) (b sb ssb : ℤ) : N.n70.eval (envIM s b sb ssb) = UsB.N.n59.eval (envIS s b sb ssb) := rfl
theorem u71 (s : Sh) (b sb ssb : ℤ) : N.n71.eval (envIM s b sb ssb) = UsB.N.n60.eval (envIS s b sb ssb) := rfl
theorem u72 (s : Sh) (b sb ssb : ℤ) : N.n72.eval (envIM s b sb ssb) = UsB.N.n61.eval (envIS s b sb ssb) := rfl
theorem u73 (s : Sh) (b sb ssb : ℤ) : N.n73.eval (envIM s b sb ssb) = UsB.N.n62.eval (envIS s b sb ssb) := rfl
theorem u74 (s : Sh) (b sb ssb : ℤ) : N.n74.eval (envIM s b sb ssb) = UsB.N.n63.eval (envIS s b sb ssb) := rfl
theorem u75 (s : Sh) (b sb ssb : ℤ) : N.n75.eval (envIM s b sb ssb) = UsB.N.n64.eval (envIS s b sb ssb) := rfl
theorem u76 (s : Sh) (b sb ssb : ℤ) : N.n76.eval (envIM s b sb ssb) = UsB.N.n65.eval (envIS s b sb ssb) := rfl
theorem u77 (s : Sh) (b sb ssb : ℤ) : N.n77.eval (envIM s b sb ssb) = UsB.N.n66.eval (envIS s b sb ssb) := rfl
theorem u78 (s : Sh) (b sb ssb : ℤ) : N.n78.eval (envIM s b sb ssb) = UsB.N.n67.eval (envIS s b sb ssb) := rfl
theorem u79 (s : Sh) (b sb ssb : ℤ) : N.n79.eval (envIM s b sb ssb) = UsB.N.n68.eval (envIS s b sb ssb) := rfl
theorem u80 (s : Sh) (b sb ssb : ℤ) : N.n80.eval (envIM s b sb ssb) = UsB.N.n69.eval (envIS s b sb ssb) := rfl
theorem u81 (s : Sh) (b sb ssb : ℤ) : N.n81.eval (envIM s b sb ssb) = UsB.N.n70.eval (envIS s b sb ssb) := rfl
theorem u82 (s : Sh) (b sb ssb : ℤ) : N.n82.eval (envIM s b sb ssb) = UsB.N.n71.eval (envIS s b sb ssb) := rfl
theorem u83 (s : Sh) (b sb ssb : ℤ) : N.n83.eval (envIM s b sb ssb) = UsB.N.n72.eval (envIS s b sb ssb) := rfl
theorem u84 (s : Sh) (b sb ssb : ℤ) : N.n84.eval (envIM s b sb ssb) = UsB.N.n73.eval (envIS s b sb ssb) := rfl
theorem u85 (s : Sh) (b sb ssb : ℤ) : N.n85.eval (envIM s b sb ssb) = UsB.N.n74.eval (envIS s b sb ssb) := rfl
theorem u86 (s : Sh) (b sb ssb : ℤ) : N.n86.eval (envIM s b sb ssb) = UsB.N.n75.eval (envIS s b sb ssb) := rfl
theorem u87 (s : Sh) (b sb ssb : ℤ) : N.n87.eval (envIM s b sb ssb) = UsB.N.n76.eval (envIS s b sb ssb) := rfl
theorem u130 (s : Sh) (b sb ssb : ℤ) : N.n130.eval (envIM s b sb ssb) = UsB.N.n118.eval (envIS s b sb ssb) := rfl
theorem u131 (s : Sh) (b sb ssb : ℤ) : N.n131.eval (envIM s b sb ssb) = UsB.N.n119.eval (envIS s b sb ssb) := rfl
theorem u132 (s : Sh) (b sb ssb : ℤ) : N.n132.eval (envIM s b sb ssb) = UsB.N.n120.eval (envIS s b sb ssb) := rfl
theorem u134 (s : Sh) (b sb ssb : ℤ) : N.n134.eval (envIM s b sb ssb) = UsB.N.n122.eval (envIS s b sb ssb) := rfl
theorem u135 (s : Sh) (b sb ssb : ℤ) : N.n135.eval (envIM s b sb ssb) = UsB.N.n123.eval (envIS s b sb ssb) := rfl
theorem u136 (s : Sh) (b sb ssb : ℤ) : N.n136.eval (envIM s b sb ssb) = UsB.N.n124.eval (envIS s b sb ssb) := rfl
theorem u139 (s : Sh) (b sb ssb : ℤ) : N.n139.eval (envIM s b sb ssb) = UsB.N.n126.eval (envIS s b sb ssb) := rfl
theorem u140 (s : Sh) (b sb ssb : ℤ) : N.n140.eval (envIM s b sb ssb) = UsB.N.n127.eval (envIS s b sb ssb) := rfl
theorem u141 (s : Sh) (b sb ssb : ℤ) : N.n141.eval (envIM s b sb ssb) = UsB.N.n128.eval (envIS s b sb ssb) := rfl
theorem u143 (s : Sh) (b sb ssb : ℤ) : N.n143.eval (envIM s b sb ssb) = UsB.N.n130.eval (envIS s b sb ssb) := rfl
theorem u144 (s : Sh) (b sb ssb : ℤ) : N.n144.eval (envIM s b sb ssb) = UsB.N.n131.eval (envIS s b sb ssb) := rfl
theorem u145 (s : Sh) (b sb ssb : ℤ) : N.n145.eval (envIM s b sb ssb) = UsB.N.n132.eval (envIS s b sb ssb) := rfl
theorem u149 (s : Sh) (b sb ssb : ℤ) : N.n149.eval (envIM s b sb ssb) = UsB.N.n135.eval (envIS s b sb ssb) := rfl
theorem u150 (s : Sh) (b sb ssb : ℤ) : N.n150.eval (envIM s b sb ssb) = UsB.N.n136.eval (envIS s b sb ssb) := rfl
theorem u151 (s : Sh) (b sb ssb : ℤ) : N.n151.eval (envIM s b sb ssb) = UsB.N.n137.eval (envIS s b sb ssb) := rfl
theorem u153 (s : Sh) (b sb ssb : ℤ) : N.n153.eval (envIM s b sb ssb) = UsB.N.n139.eval (envIS s b sb ssb) := rfl
theorem u154 (s : Sh) (b sb ssb : ℤ) : N.n154.eval (envIM s b sb ssb) = UsB.N.n140.eval (envIS s b sb ssb) := rfl
theorem u155 (s : Sh) (b sb ssb : ℤ) : N.n155.eval (envIM s b sb ssb) = UsB.N.n141.eval (envIS s b sb ssb) := rfl
theorem u156 (s : Sh) (b sb ssb : ℤ) : N.n156.eval (envIM s b sb ssb) = UsB.N.n142.eval (envIS s b sb ssb) := rfl
theorem u158 (s : Sh) (b sb ssb : ℤ) : N.n158.eval (envIM s b sb ssb) = UsB.N.n143.eval (envIS s b sb ssb) := rfl
theorem u159 (s : Sh) (b sb ssb : ℤ) : N.n159.eval (envIM s b sb ssb) = UsB.N.n144.eval (envIS s b sb ssb) := rfl
theorem u160 (s : Sh) (b sb ssb : ℤ) : N.n160.eval (envIM s b sb ssb) = UsB.N.n145.eval (envIS s b sb ssb) := rfl


theorem e6 {s : Sh} (h : PreT s) (b sb ssb : ℤ) : N.n6.eval (envIM s b sb ssb) = some (if s.T ≤ s.t then 1 else 0) :=
  (t6 s b sb ssb).trans (AddSym.e6 h)
theorem e26 {s : Sh} (h : PreT s) (b sb ssb : ℤ) : N.n26.eval (envIM s b sb ssb) = some s.q :=
  (t26 s b sb ssb).trans (AddSym.e26 h)
theorem e41 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n41.eval (envIM s b sb ssb) = some (8 * s.r) :=
  (t41 s b sb ssb).trans (AddSym.e41 h)
theorem e47 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n47.eval (envIM s b sb ssb) = some (if s.n < 8 * s.r + 8 then 1 else 0) :=
  (t47 s b sb ssb).trans (AddSym.e47 h)
theorem e57 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n57.eval (envIM s b sb ssb) = some 0 :=
  (t57 s b sb ssb).trans (AddSym.e57 h)
theorem e54 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n54.eval (envIM s b sb ssb) = some (s.A + 16 * s.r) :=
  (t54 s b sb ssb).trans (AddSym.e54 h)
theorem e58 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n58.eval (envIM s b sb ssb) = some (s.P + 16 * s.r) :=
  (t58 s b sb ssb).trans (AddSym.e66 h)
theorem e61 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n61.eval (envIM s b sb ssb) = some (s.P + 16 * s.r) :=
  (t61 s b sb ssb).trans (AddSym.e69 h)
theorem e63 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n63.eval (envIM s b sb ssb) = some ((s.P + 16 * s.r) + 4) :=
  (t63 s b sb ssb).trans (AddSym.e71 h)
theorem e64 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n64.eval (envIM s b sb ssb) = some ((s.P + 16 * s.r) + 8) :=
  (t64 s b sb ssb).trans (AddSym.e72 h)
theorem e66 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n66.eval (envIM s b sb ssb) = some ((s.P + 16 * s.r) + 12) :=
  (t66 s b sb ssb).trans (AddSym.e74 h)
theorem e67 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n67.eval (envIM s b sb ssb) = some ((s.A + 16 * s.r) + 4) :=
  (t67 s b sb ssb).trans (AddSym.e75 h)
theorem e68 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n68.eval (envIM s b sb ssb) = some ((s.A + 16 * s.r) + 8) :=
  (t68 s b sb ssb).trans (AddSym.e76 h)
theorem e69 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n69.eval (envIM s b sb ssb) = some ((s.A + 16 * s.r) + 12) :=
  (t69 s b sb ssb).trans (AddSym.e77 h)
theorem e89 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n89.eval (envIM s b sb ssb) = some (if s.n ≤ 8 * s.r then 1 else 0) :=
  (t89 s b sb ssb).trans (AddSym.e82 h)
theorem e94 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n94.eval (envIM s b sb ssb) = some (if s.n ≤ 8 * s.r + 1 then 1 else 0) :=
  (t94 s b sb ssb).trans (AddSym.e87 h)
theorem e99 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n99.eval (envIM s b sb ssb) = some (if s.n ≤ 8 * s.r + 2 then 1 else 0) :=
  (t99 s b sb ssb).trans (AddSym.e92 h)
theorem e104 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n104.eval (envIM s b sb ssb) = some (if s.n ≤ 8 * s.r + 3 then 1 else 0) :=
  (t104 s b sb ssb).trans (AddSym.e97 h)
theorem e109 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n109.eval (envIM s b sb ssb) = some (if s.n ≤ 8 * s.r + 4 then 1 else 0) :=
  (t109 s b sb ssb).trans (AddSym.e102 h)
theorem e115 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n115.eval (envIM s b sb ssb) = some (if s.n ≤ 8 * s.r + 5 then 1 else 0) :=
  (t115 s b sb ssb).trans (AddSym.e108 h)
theorem e121 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n121.eval (envIM s b sb ssb) = some (if s.n ≤ 8 * s.r + 6 then 1 else 0) :=
  (t121 s b sb ssb).trans (AddSym.e114 h)
theorem e127 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n127.eval (envIM s b sb ssb) = some (if s.n ≤ 8 * s.r + 7 then 1 else 0) :=
  (t127 s b sb ssb).trans (AddSym.e120 h)
theorem e128 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n128.eval (envIM s b sb ssb) = some ((s.P + 16 * s.r) + 2) :=
  (t128 s b sb ssb).trans (AddSym.e121 h)
theorem e129 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n129.eval (envIM s b sb ssb) = some ((s.A + 16 * s.r) + 2) :=
  (t129 s b sb ssb).trans (AddSym.e122 h)
theorem e133 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n133.eval (envIM s b sb ssb) = some ((s.P + 16 * s.r) + 4) :=
  (t133 s b sb ssb).trans (AddSym.e124 h)
theorem e137 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n137.eval (envIM s b sb ssb) = some ((s.P + 16 * s.r) + 6) :=
  (t137 s b sb ssb).trans (AddSym.e125 h)
theorem e138 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n138.eval (envIM s b sb ssb) = some ((s.A + 16 * s.r) + 6) :=
  (t138 s b sb ssb).trans (AddSym.e126 h)
theorem e142 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n142.eval (envIM s b sb ssb) = some ((s.P + 16 * s.r) + 8) :=
  (t142 s b sb ssb).trans (AddSym.e128 h)
theorem e147 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n147.eval (envIM s b sb ssb) = some ((s.P + 16 * s.r) + 10) :=
  (t147 s b sb ssb).trans (AddSym.e130 h)
theorem e148 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n148.eval (envIM s b sb ssb) = some ((s.A + 16 * s.r) + 10) :=
  (t148 s b sb ssb).trans (AddSym.e131 h)
theorem e152 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n152.eval (envIM s b sb ssb) = some ((s.P + 16 * s.r) + 12) :=
  (t152 s b sb ssb).trans (AddSym.e133 h)
theorem e79 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n79.eval (envIM s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r) * ssb)) :=
  (u79 s b sb ssb).trans (UsB.e68 h hs)
theorem e81 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n81.eval (envIM s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 1) * ssb)) :=
  (u81 s b sb ssb).trans (UsB.e70 h hs)
theorem e82 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n82.eval (envIM s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 2) * ssb)) :=
  (u82 s b sb ssb).trans (UsB.e71 h hs)
theorem e83 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n83.eval (envIM s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 3) * ssb)) :=
  (u83 s b sb ssb).trans (UsB.e72 h hs)
theorem e84 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n84.eval (envIM s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 4) * ssb)) :=
  (u84 s b sb ssb).trans (UsB.e73 h hs)
theorem e85 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n85.eval (envIM s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 5) * ssb)) :=
  (u85 s b sb ssb).trans (UsB.e74 h hs)
theorem e86 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n86.eval (envIM s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 6) * ssb)) :=
  (u86 s b sb ssb).trans (UsB.e75 h hs)
theorem e87 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n87.eval (envIM s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 7) * ssb)) :=
  (u87 s b sb ssb).trans (UsB.e76 h hs)
theorem e132 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n132.eval (envIM s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 1) * ssb)) :=
  (u132 s b sb ssb).trans (UsB.e120 h hs)
theorem e136 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n136.eval (envIM s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 2) * ssb)) :=
  (u136 s b sb ssb).trans (UsB.e124 h hs)
theorem e141 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n141.eval (envIM s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 3) * ssb)) :=
  (u141 s b sb ssb).trans (UsB.e128 h hs)
theorem e145 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n145.eval (envIM s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 4) * ssb)) :=
  (u145 s b sb ssb).trans (UsB.e132 h hs)
theorem e151 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n151.eval (envIM s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 5) * ssb)) :=
  (u151 s b sb ssb).trans (UsB.e137 h hs)
theorem e155 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n155.eval (envIM s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 6) * ssb)) :=
  (u155 s b sb ssb).trans (UsB.e141 h hs)

end Sol.B16M
