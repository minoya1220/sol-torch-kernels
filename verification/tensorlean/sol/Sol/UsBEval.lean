import Sol.UsBNodes
import Sol.UnSymEval

/-! # Address facts for the 16-bit one-input kernel with a strided input

As `F32SEval.lean` for 16-bit elements: the window, guard and output terms are the contiguous 16-bit
one-input kernel's (`UnSymEval.lean`, `rfl`), with the output in every pointer field of the shape, and
element `k` of the thread's input row is read at `A + 2 (k ss)`, where `A = a + 2 q sa`. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.UsB
open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P PreT PreW qW rFacts envI)
open Sol.UnSym (envIU)
open IntEval

/-- The strided kernel's integer valuation: the input's pointer, row stride and element step from the
arguments, everything else as in the contiguous one-input kernel. -/
def envIS (s : Sh) (a sa ss : ℤ) : Var → Option ℤ
  | .tid => some s.tid
  | .sreg .ctaidX => some s.cx
  | .param 0 .w64 => some a
  | .param 8 .w64 => some s.o
  | .param 16 .w32 => some s.n
  | .param 20 .w32 => some s.W
  | .param 24 .w32 => some s.T
  | .param 32 .w32 => some sa
  | .param 36 .w32 => some s.so
  | .param 40 .w32 => some ss
  | _ => none

theorem t0 (s : Sh) (a sa ss : ℤ) : N.n0.eval (envIS s a sa ss) = UnSym.N.n0.eval (envIU s) := rfl
theorem t1 (s : Sh) (a sa ss : ℤ) : N.n1.eval (envIS s a sa ss) = UnSym.N.n1.eval (envIU s) := rfl
theorem t2 (s : Sh) (a sa ss : ℤ) : N.n2.eval (envIS s a sa ss) = UnSym.N.n2.eval (envIU s) := rfl
theorem t3 (s : Sh) (a sa ss : ℤ) : N.n3.eval (envIS s a sa ss) = UnSym.N.n3.eval (envIU s) := rfl
theorem t4 (s : Sh) (a sa ss : ℤ) : N.n4.eval (envIS s a sa ss) = UnSym.N.n4.eval (envIU s) := rfl
theorem t5 (s : Sh) (a sa ss : ℤ) : N.n5.eval (envIS s a sa ss) = UnSym.N.n5.eval (envIU s) := rfl
theorem t6 (s : Sh) (a sa ss : ℤ) : N.n6.eval (envIS s a sa ss) = UnSym.N.n6.eval (envIU s) := rfl
theorem t7 (s : Sh) (a sa ss : ℤ) : N.n7.eval (envIS s a sa ss) = UnSym.N.n7.eval (envIU s) := rfl
theorem t8 (s : Sh) (a sa ss : ℤ) : N.n8.eval (envIS s a sa ss) = UnSym.N.n8.eval (envIU s) := rfl
theorem t9 (s : Sh) (a sa ss : ℤ) : N.n9.eval (envIS s a sa ss) = UnSym.N.n9.eval (envIU s) := rfl
theorem t10 (s : Sh) (a sa ss : ℤ) : N.n10.eval (envIS s a sa ss) = UnSym.N.n10.eval (envIU s) := rfl
theorem t11 (s : Sh) (a sa ss : ℤ) : N.n11.eval (envIS s a sa ss) = UnSym.N.n11.eval (envIU s) := rfl
theorem t12 (s : Sh) (a sa ss : ℤ) : N.n12.eval (envIS s a sa ss) = UnSym.N.n12.eval (envIU s) := rfl
theorem t13 (s : Sh) (a sa ss : ℤ) : N.n13.eval (envIS s a sa ss) = UnSym.N.n13.eval (envIU s) := rfl
theorem t14 (s : Sh) (a sa ss : ℤ) : N.n14.eval (envIS s a sa ss) = UnSym.N.n14.eval (envIU s) := rfl
theorem t15 (s : Sh) (a sa ss : ℤ) : N.n15.eval (envIS s a sa ss) = UnSym.N.n15.eval (envIU s) := rfl
theorem t16 (s : Sh) (a sa ss : ℤ) : N.n16.eval (envIS s a sa ss) = UnSym.N.n16.eval (envIU s) := rfl
theorem t17 (s : Sh) (a sa ss : ℤ) : N.n17.eval (envIS s a sa ss) = UnSym.N.n17.eval (envIU s) := rfl
theorem t18 (s : Sh) (a sa ss : ℤ) : N.n18.eval (envIS s a sa ss) = UnSym.N.n18.eval (envIU s) := rfl
theorem t19 (s : Sh) (a sa ss : ℤ) : N.n19.eval (envIS s a sa ss) = UnSym.N.n19.eval (envIU s) := rfl
theorem t20 (s : Sh) (a sa ss : ℤ) : N.n20.eval (envIS s a sa ss) = UnSym.N.n20.eval (envIU s) := rfl
theorem t21 (s : Sh) (a sa ss : ℤ) : N.n21.eval (envIS s a sa ss) = UnSym.N.n21.eval (envIU s) := rfl
theorem t22 (s : Sh) (a sa ss : ℤ) : N.n22.eval (envIS s a sa ss) = UnSym.N.n22.eval (envIU s) := rfl
theorem t23 (s : Sh) (a sa ss : ℤ) : N.n23.eval (envIS s a sa ss) = UnSym.N.n23.eval (envIU s) := rfl
theorem t24 (s : Sh) (a sa ss : ℤ) : N.n24.eval (envIS s a sa ss) = UnSym.N.n24.eval (envIU s) := rfl
theorem t25 (s : Sh) (a sa ss : ℤ) : N.n25.eval (envIS s a sa ss) = UnSym.N.n25.eval (envIU s) := rfl
theorem t26 (s : Sh) (a sa ss : ℤ) : N.n26.eval (envIS s a sa ss) = UnSym.N.n26.eval (envIU s) := rfl
theorem t27 (s : Sh) (a sa ss : ℤ) : N.n27.eval (envIS s a sa ss) = UnSym.N.n27.eval (envIU s) := rfl
theorem t28 (s : Sh) (a sa ss : ℤ) : N.n28.eval (envIS s a sa ss) = UnSym.N.n28.eval (envIU s) := rfl
theorem t29 (s : Sh) (a sa ss : ℤ) : N.n29.eval (envIS s a sa ss) = UnSym.N.n29.eval (envIU s) := rfl
theorem t30 (s : Sh) (a sa ss : ℤ) : N.n30.eval (envIS s a sa ss) = UnSym.N.n30.eval (envIU s) := rfl
theorem t31 (s : Sh) (a sa ss : ℤ) : N.n31.eval (envIS s a sa ss) = UnSym.N.n31.eval (envIU s) := rfl
theorem t32 (s : Sh) (a sa ss : ℤ) : N.n32.eval (envIS s a sa ss) = UnSym.N.n32.eval (envIU s) := rfl
theorem t33 (s : Sh) (a sa ss : ℤ) : N.n33.eval (envIS s a sa ss) = UnSym.N.n33.eval (envIU s) := rfl
theorem t34 (s : Sh) (a sa ss : ℤ) : N.n34.eval (envIS s a sa ss) = UnSym.N.n34.eval (envIU s) := rfl
theorem t35 (s : Sh) (a sa ss : ℤ) : N.n35.eval (envIS s a sa ss) = UnSym.N.n35.eval (envIU s) := rfl
theorem t36 (s : Sh) (a sa ss : ℤ) : N.n36.eval (envIS s a sa ss) = UnSym.N.n36.eval (envIU s) := rfl
theorem t37 (s : Sh) (a sa ss : ℤ) : N.n37.eval (envIS s a sa ss) = UnSym.N.n37.eval (envIU s) := rfl
theorem t38 (s : Sh) (a sa ss : ℤ) : N.n38.eval (envIS s a sa ss) = UnSym.N.n38.eval (envIU s) := rfl
theorem t39 (s : Sh) (a sa ss : ℤ) : N.n39.eval (envIS s a sa ss) = UnSym.N.n39.eval (envIU s) := rfl
theorem t40 (s : Sh) (a sa ss : ℤ) : N.n40.eval (envIS s a sa ss) = UnSym.N.n40.eval (envIU s) := rfl
theorem t41 (s : Sh) (a sa ss : ℤ) : N.n41.eval (envIS s a sa ss) = UnSym.N.n41.eval (envIU s) := rfl
theorem t42 (s : Sh) (a sa ss : ℤ) : N.n42.eval (envIS s a sa ss) = UnSym.N.n42.eval (envIU s) := rfl
theorem t43 (s : Sh) (a sa ss : ℤ) : N.n43.eval (envIS s a sa ss) = UnSym.N.n43.eval (envIU s) := rfl
theorem t44 (s : Sh) (a sa ss : ℤ) : N.n44.eval (envIS s a sa ss) = UnSym.N.n44.eval (envIU s) := rfl
theorem t45 (s : Sh) (a sa ss : ℤ) : N.n45.eval (envIS s a sa ss) = UnSym.N.n45.eval (envIU s) := rfl
theorem t46 (s : Sh) (a sa ss : ℤ) : N.n46.eval (envIS s a sa ss) = UnSym.N.n46.eval (envIU s) := rfl
theorem t47 (s : Sh) (a sa ss : ℤ) : N.n47.eval (envIS s a sa ss) = UnSym.N.n47.eval (envIU s) := rfl
theorem t48 (s : Sh) (a sa ss : ℤ) : N.n48.eval (envIS s a sa ss) = UnSym.N.n53.eval (envIU s) := rfl
theorem t49 (s : Sh) (a sa ss : ℤ) : N.n49.eval (envIS s a sa ss) = UnSym.N.n58.eval (envIU s) := rfl
theorem t50 (s : Sh) (a sa ss : ℤ) : N.n50.eval (envIS s a sa ss) = UnSym.N.n55.eval (envIU s) := rfl
theorem t51 (s : Sh) (a sa ss : ℤ) : N.n51.eval (envIS s a sa ss) = UnSym.N.n59.eval (envIU s) := rfl
theorem t52 (s : Sh) (a sa ss : ℤ) : N.n52.eval (envIS s a sa ss) = UnSym.N.n60.eval (envIU s) := rfl
theorem t53 (s : Sh) (a sa ss : ℤ) : N.n53.eval (envIS s a sa ss) = UnSym.N.n61.eval (envIU s) := rfl
theorem t54 (s : Sh) (a sa ss : ℤ) : N.n54.eval (envIS s a sa ss) = UnSym.N.n62.eval (envIU s) := rfl
theorem t55 (s : Sh) (a sa ss : ℤ) : N.n55.eval (envIS s a sa ss) = UnSym.N.n63.eval (envIU s) := rfl
theorem t56 (s : Sh) (a sa ss : ℤ) : N.n56.eval (envIS s a sa ss) = UnSym.N.n64.eval (envIU s) := rfl
theorem t57 (s : Sh) (a sa ss : ℤ) : N.n57.eval (envIS s a sa ss) = UnSym.N.n65.eval (envIU s) := rfl
theorem t58 (s : Sh) (a sa ss : ℤ) : N.n58.eval (envIS s a sa ss) = UnSym.N.n66.eval (envIU s) := rfl
theorem t77 (s : Sh) (a sa ss : ℤ) : N.n77.eval (envIS s a sa ss) = UnSym.N.n70.eval (envIU s) := rfl
theorem t78 (s : Sh) (a sa ss : ℤ) : N.n78.eval (envIS s a sa ss) = UnSym.N.n71.eval (envIU s) := rfl
theorem t79 (s : Sh) (a sa ss : ℤ) : N.n79.eval (envIS s a sa ss) = UnSym.N.n72.eval (envIU s) := rfl
theorem t80 (s : Sh) (a sa ss : ℤ) : N.n80.eval (envIS s a sa ss) = UnSym.N.n73.eval (envIU s) := rfl
theorem t81 (s : Sh) (a sa ss : ℤ) : N.n81.eval (envIS s a sa ss) = UnSym.N.n74.eval (envIU s) := rfl
theorem t82 (s : Sh) (a sa ss : ℤ) : N.n82.eval (envIS s a sa ss) = UnSym.N.n75.eval (envIU s) := rfl
theorem t83 (s : Sh) (a sa ss : ℤ) : N.n83.eval (envIS s a sa ss) = UnSym.N.n76.eval (envIU s) := rfl
theorem t84 (s : Sh) (a sa ss : ℤ) : N.n84.eval (envIS s a sa ss) = UnSym.N.n77.eval (envIU s) := rfl
theorem t85 (s : Sh) (a sa ss : ℤ) : N.n85.eval (envIS s a sa ss) = UnSym.N.n78.eval (envIU s) := rfl
theorem t86 (s : Sh) (a sa ss : ℤ) : N.n86.eval (envIS s a sa ss) = UnSym.N.n79.eval (envIU s) := rfl
theorem t87 (s : Sh) (a sa ss : ℤ) : N.n87.eval (envIS s a sa ss) = UnSym.N.n80.eval (envIU s) := rfl
theorem t88 (s : Sh) (a sa ss : ℤ) : N.n88.eval (envIS s a sa ss) = UnSym.N.n81.eval (envIU s) := rfl
theorem t89 (s : Sh) (a sa ss : ℤ) : N.n89.eval (envIS s a sa ss) = UnSym.N.n82.eval (envIU s) := rfl
theorem t90 (s : Sh) (a sa ss : ℤ) : N.n90.eval (envIS s a sa ss) = UnSym.N.n83.eval (envIU s) := rfl
theorem t91 (s : Sh) (a sa ss : ℤ) : N.n91.eval (envIS s a sa ss) = UnSym.N.n84.eval (envIU s) := rfl
theorem t92 (s : Sh) (a sa ss : ℤ) : N.n92.eval (envIS s a sa ss) = UnSym.N.n85.eval (envIU s) := rfl
theorem t93 (s : Sh) (a sa ss : ℤ) : N.n93.eval (envIS s a sa ss) = UnSym.N.n86.eval (envIU s) := rfl
theorem t94 (s : Sh) (a sa ss : ℤ) : N.n94.eval (envIS s a sa ss) = UnSym.N.n87.eval (envIU s) := rfl
theorem t95 (s : Sh) (a sa ss : ℤ) : N.n95.eval (envIS s a sa ss) = UnSym.N.n88.eval (envIU s) := rfl
theorem t96 (s : Sh) (a sa ss : ℤ) : N.n96.eval (envIS s a sa ss) = UnSym.N.n89.eval (envIU s) := rfl
theorem t97 (s : Sh) (a sa ss : ℤ) : N.n97.eval (envIS s a sa ss) = UnSym.N.n90.eval (envIU s) := rfl
theorem t98 (s : Sh) (a sa ss : ℤ) : N.n98.eval (envIS s a sa ss) = UnSym.N.n91.eval (envIU s) := rfl
theorem t99 (s : Sh) (a sa ss : ℤ) : N.n99.eval (envIS s a sa ss) = UnSym.N.n92.eval (envIU s) := rfl
theorem t100 (s : Sh) (a sa ss : ℤ) : N.n100.eval (envIS s a sa ss) = UnSym.N.n93.eval (envIU s) := rfl
theorem t101 (s : Sh) (a sa ss : ℤ) : N.n101.eval (envIS s a sa ss) = UnSym.N.n94.eval (envIU s) := rfl
theorem t102 (s : Sh) (a sa ss : ℤ) : N.n102.eval (envIS s a sa ss) = UnSym.N.n95.eval (envIU s) := rfl
theorem t103 (s : Sh) (a sa ss : ℤ) : N.n103.eval (envIS s a sa ss) = UnSym.N.n96.eval (envIU s) := rfl
theorem t104 (s : Sh) (a sa ss : ℤ) : N.n104.eval (envIS s a sa ss) = UnSym.N.n97.eval (envIU s) := rfl
theorem t105 (s : Sh) (a sa ss : ℤ) : N.n105.eval (envIS s a sa ss) = UnSym.N.n98.eval (envIU s) := rfl
theorem t106 (s : Sh) (a sa ss : ℤ) : N.n106.eval (envIS s a sa ss) = UnSym.N.n99.eval (envIU s) := rfl
theorem t107 (s : Sh) (a sa ss : ℤ) : N.n107.eval (envIS s a sa ss) = UnSym.N.n100.eval (envIU s) := rfl
theorem t108 (s : Sh) (a sa ss : ℤ) : N.n108.eval (envIS s a sa ss) = UnSym.N.n101.eval (envIU s) := rfl
theorem t109 (s : Sh) (a sa ss : ℤ) : N.n109.eval (envIS s a sa ss) = UnSym.N.n102.eval (envIU s) := rfl
theorem t110 (s : Sh) (a sa ss : ℤ) : N.n110.eval (envIS s a sa ss) = UnSym.N.n103.eval (envIU s) := rfl
theorem t111 (s : Sh) (a sa ss : ℤ) : N.n111.eval (envIS s a sa ss) = UnSym.N.n104.eval (envIU s) := rfl
theorem t112 (s : Sh) (a sa ss : ℤ) : N.n112.eval (envIS s a sa ss) = UnSym.N.n105.eval (envIU s) := rfl
theorem t113 (s : Sh) (a sa ss : ℤ) : N.n113.eval (envIS s a sa ss) = UnSym.N.n106.eval (envIU s) := rfl
theorem t114 (s : Sh) (a sa ss : ℤ) : N.n114.eval (envIS s a sa ss) = UnSym.N.n107.eval (envIU s) := rfl
theorem t115 (s : Sh) (a sa ss : ℤ) : N.n115.eval (envIS s a sa ss) = UnSym.N.n108.eval (envIU s) := rfl
theorem t116 (s : Sh) (a sa ss : ℤ) : N.n116.eval (envIS s a sa ss) = UnSym.N.n109.eval (envIU s) := rfl
theorem t117 (s : Sh) (a sa ss : ℤ) : N.n117.eval (envIS s a sa ss) = UnSym.N.n110.eval (envIU s) := rfl
theorem t121 (s : Sh) (a sa ss : ℤ) : N.n121.eval (envIS s a sa ss) = UnSym.N.n112.eval (envIU s) := rfl
theorem t125 (s : Sh) (a sa ss : ℤ) : N.n125.eval (envIS s a sa ss) = UnSym.N.n113.eval (envIU s) := rfl
theorem t129 (s : Sh) (a sa ss : ℤ) : N.n129.eval (envIS s a sa ss) = UnSym.N.n115.eval (envIU s) := rfl
theorem t134 (s : Sh) (a sa ss : ℤ) : N.n134.eval (envIS s a sa ss) = UnSym.N.n117.eval (envIU s) := rfl
theorem t138 (s : Sh) (a sa ss : ℤ) : N.n138.eval (envIS s a sa ss) = UnSym.N.n119.eval (envIU s) := rfl

/-! The contiguous kernel's lemmas, carried over. -/
theorem e6 {s : Sh} (h : PreT s) (a sa ss : ℤ) : N.n6.eval (envIS s a sa ss) = some (if s.T ≤ s.t then 1 else 0) :=
  (t6 s a sa ss).trans (UnSym.e6 h)
theorem e26 {s : Sh} (h : PreT s) (a sa ss : ℤ) : N.n26.eval (envIS s a sa ss) = some s.q :=
  (t26 s a sa ss).trans (UnSym.e26 h)
theorem e41 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n41.eval (envIS s a sa ss) = some (8 * s.r) :=
  (t41 s a sa ss).trans (UnSym.e41 h)
theorem e47 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n47.eval (envIS s a sa ss) = some (if s.n < 8 * s.r + 8 then 1 else 0) :=
  (t47 s a sa ss).trans (UnSym.e47 h)
theorem e49 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n49.eval (envIS s a sa ss) = some (s.P + 16 * s.r) :=
  (t49 s a sa ss).trans (UnSym.e58 h)
theorem e53 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n53.eval (envIS s a sa ss) = some (s.P + 16 * s.r) :=
  (t53 s a sa ss).trans (UnSym.e61 h)
theorem e55 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n55.eval (envIS s a sa ss) = some ((s.P + 16 * s.r) + 4) :=
  (t55 s a sa ss).trans (UnSym.e63 h)
theorem e56 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n56.eval (envIS s a sa ss) = some ((s.P + 16 * s.r) + 8) :=
  (t56 s a sa ss).trans (UnSym.e64 h)
theorem e58 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n58.eval (envIS s a sa ss) = some ((s.P + 16 * s.r) + 12) :=
  (t58 s a sa ss).trans (UnSym.e66 h)
theorem e78 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n78.eval (envIS s a sa ss) = some (if s.n ≤ 8 * s.r then 1 else 0) :=
  (t78 s a sa ss).trans (UnSym.e71 h)
theorem e83 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n83.eval (envIS s a sa ss) = some (if s.n ≤ 8 * s.r + 1 then 1 else 0) :=
  (t83 s a sa ss).trans (UnSym.e76 h)
theorem e88 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n88.eval (envIS s a sa ss) = some (if s.n ≤ 8 * s.r + 2 then 1 else 0) :=
  (t88 s a sa ss).trans (UnSym.e81 h)
theorem e93 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n93.eval (envIS s a sa ss) = some (if s.n ≤ 8 * s.r + 3 then 1 else 0) :=
  (t93 s a sa ss).trans (UnSym.e86 h)
theorem e98 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n98.eval (envIS s a sa ss) = some (if s.n ≤ 8 * s.r + 4 then 1 else 0) :=
  (t98 s a sa ss).trans (UnSym.e91 h)
theorem e104 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n104.eval (envIS s a sa ss) = some (if s.n ≤ 8 * s.r + 5 then 1 else 0) :=
  (t104 s a sa ss).trans (UnSym.e97 h)
theorem e110 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n110.eval (envIS s a sa ss) = some (if s.n ≤ 8 * s.r + 6 then 1 else 0) :=
  (t110 s a sa ss).trans (UnSym.e103 h)
theorem e116 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n116.eval (envIS s a sa ss) = some (if s.n ≤ 8 * s.r + 7 then 1 else 0) :=
  (t116 s a sa ss).trans (UnSym.e109 h)
theorem e117 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n117.eval (envIS s a sa ss) = some ((s.P + 16 * s.r) + 2) :=
  (t117 s a sa ss).trans (UnSym.e110 h)
theorem e121 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n121.eval (envIS s a sa ss) = some ((s.P + 16 * s.r) + 4) :=
  (t121 s a sa ss).trans (UnSym.e112 h)
theorem e125 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n125.eval (envIS s a sa ss) = some ((s.P + 16 * s.r) + 6) :=
  (t125 s a sa ss).trans (UnSym.e113 h)
theorem e129 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n129.eval (envIS s a sa ss) = some ((s.P + 16 * s.r) + 8) :=
  (t129 s a sa ss).trans (UnSym.e115 h)
theorem e134 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n134.eval (envIS s a sa ss) = some ((s.P + 16 * s.r) + 10) :=
  (t134 s a sa ss).trans (UnSym.e117 h)
theorem e138 {s : Sh} (h : PreW s) (a sa ss : ℤ) : N.n138.eval (envIS s a sa ss) = some ((s.P + 16 * s.r) + 12) :=
  (t138 s a sa ss).trans (UnSym.e119 h)

/-! ## The strided input -/

/-- What the input needs: pointer, row stride and element step nonnegative, everything fits. -/
structure PreS (s : Sh) (a sa ss : ℤ) : Prop where
  a0 : 0 ≤ a
  sa0 : 0 ≤ sa
  sa1 : sa < 2 ^ 31
  ss0 : 0 ≤ ss
  ss1 : ss < 2 ^ 31
  qa : s.q * sa < 2 ^ 31
  aEnd : a + 2 * (s.q * sa) + 2 * ((8 * s.W) * ss) + 64 < 2 ^ 62

/-- The start of the thread's input row. -/
def Sh.AS (s : Sh) (a sa : ℤ) : ℤ := a + 2 * (s.q * sa)

theorem e63 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n63.eval (envIS s a sa ss) = some (Sh.AS s a sa) := by
  have hT := h.toPreT; have := hT.W1; have := hT.W2; have hqq := qW hT; have := hT.t1
  have hqs : 0 ≤ s.q * sa := Int.mul_nonneg hqq.1 hs.sa0
  have := hs.sa0; have := hs.sa1; have := hs.qa; have := hs.aEnd; have := hs.a0
  have h4 : 0 ≤ 2 * ((8 * s.W) * ss) := by have := hs.ss0; positivity
  have hm2 : s.q * sa * 2 = 2 * (s.q * sa) := by ring
  have hMe : N.n61.eval (envIS s a sa ss) = some (s.q * sa) := by
    rw [show N.n61 = .app2 (.ibin .mulLo ⟨.s, .w32⟩) N.n26 N.n60 from rfl, eval_app2 (e26 hT a sa ss) rfl,
      ev_mulLo (by bnd) (by bnd) (by bnd)]
  have hWe : N.n62.eval (envIS s a sa ss) = some (s.q * sa * 2) := by
    rw [show N.n62 = .app2 (.mulWide ⟨.s, .w32⟩) N.n61 (.const 2) from rfl, eval_app2 hMe (eval_const _),
      ev_mulWide32 rfl (by bnd) (by bnd) (by bnd)]
  rw [show N.n63 = .app2 (.ibin .add ⟨.s, .w64⟩) N.n59 N.n62 from rfl, eval_app2 rfl hWe,
    ev_add (by bnd) (by bnd) (by bnd)]
  unfold Sh.AS; congr 1; ring

theorem e65 {s : Sh} {a sa ss : ℤ} (hs : PreS s a sa ss) : N.n65.eval (envIS s a sa ss) = some ss := by
  have := hs.ss0; have := hs.ss1
  rw [show N.n65 = .app1 (.cvt true .w32 true .w64 .w64) N.n64 from rfl, eval_app1 rfl (by simp),
    ev_cvt_s32_s64 (by bnd)]

/-- A strided read: `base + 2 (k ss)` from `k`, the 64-bit element step and the row base. -/
theorem strAddr {env : Var → Option ℤ} {nK nC nM nS nB nP : SymTerm} {k ss base : ℤ}
    (hK : nK.eval env = some k) (hC : nC.eval env = some ss) (hB : nB.eval env = some base)
    (hM : nM = .app2 (.ibin .mulLo ⟨.s, .w64⟩) nK nC)
    (hS : nS = .app2 (.shl ⟨.b, .w64⟩) nM (.const ((1 : ℕ) : ℤ)))
    (hP : nP = .app2 (.ibin .add ⟨.s, .w64⟩) nB nS)
    (hk : 0 ≤ k) (hk1 : k < 2 ^ 31) (hss : 0 ≤ ss) (hs1 : ss < 2 ^ 31) (hb : 0 ≤ base)
    (hend : base + 2 * (k * ss) < 2 ^ 62) :
    nP.eval env = some (base + 2 * (k * ss)) := by
  have hks : 0 ≤ k * ss := Int.mul_nonneg hk hss
  have hk4 : k * ss * 2 ^ 1 = 2 * (k * ss) := by ring
  have hMe : nM.eval env = some (k * ss) := by
    rw [hM, eval_app2 hK hC, ev_mulLo (by bnd) (by bnd) (by bnd)]
  have hSe : nS.eval env = some (k * ss * 2 ^ 1) := by
    rw [hS, eval_app2 hMe (eval_const _), ev_shl 1 (by decide) (by bnd)]
  rw [hP, eval_app2 hB hSe, ev_add (by bnd) (by bnd) (by bnd)]
  congr 1; ring

theorem strFacts {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    0 ≤ Sh.AS s a sa ∧ 0 ≤ s.r ∧ s.r < s.W ∧ 0 ≤ ss ∧
      Sh.AS s a sa + 2 * ((8 * s.W) * ss) + 64 < 2 ^ 62 := by
  have hT := h.toPreT; have hqq := qW hT; have hr := rFacts h
  have hqs : 0 ≤ s.q * sa := Int.mul_nonneg hqq.1 hs.sa0
  have := hs.aEnd; have := hs.a0
  exact ⟨by unfold Sh.AS; omega, hr.1, hr.2, hs.ss0, by unfold Sh.AS; omega⟩

/-- `j ss ≤ (8 W) ss` for the element offsets `j ≤ 8 W`. -/
theorem stepLe {W ss j : ℤ} (hj : j ≤ 8 * W) (hss : 0 ≤ ss) : 2 * (j * ss) ≤ 2 * ((8 * W) * ss) := by
  have := Int.mul_le_mul_of_nonneg_right hj hss; omega

theorem e68 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n68.eval (envIS s a sa ss) = some (Sh.AS s a sa + 2 * ((8 * s.r) * ss)) := by
  obtain ⟨hA, hr0, hrW, hss, hend⟩ := strFacts h hs
  have := stepLe (W := s.W) (j := 8 * s.r) (by omega) hss
  have := h.toPreT.W2; have := hs.ss1
  exact strAddr (e41 h a sa ss) (e65 hs) (e63 h hs) rfl rfl rfl (by omega) (by omega) hss (by omega) hA (by omega)

theorem e69 {s : Sh} {a sa ss : ℤ} (hs : PreS s a sa ss) : N.n69.eval (envIS s a sa ss) = some (ss * 2) := by
  have := hs.ss0; have := hs.ss1
  rw [show N.n69 = .app2 (.mulWide ⟨.s, .w32⟩) N.n64 (.const 2) from rfl, eval_app2 rfl (eval_const _),
    ev_mulWide32 rfl (by bnd) (by bnd) (by bnd)]

/-- The next element of the vector path's reads: one step `2 ss` on. -/
theorem stepNext {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) {nA nB : SymTerm} {j : ℤ}
    (hB : nB = .app2 (.ibin .add ⟨.s, .w64⟩) nA N.n69) (hj0 : 0 ≤ j) (hj : j + 1 ≤ 8 * s.r + 7)
    (hA : nA.eval (envIS s a sa ss) = some (Sh.AS s a sa + 2 * (j * ss))) :
    nB.eval (envIS s a sa ss) = some (Sh.AS s a sa + 2 * ((j + 1) * ss)) := by
  obtain ⟨hA0, hr0, hrW, hss, hend⟩ := strFacts h hs
  have := stepLe (W := s.W) (j := j + 1) (by omega) hss
  have := Int.mul_nonneg hj0 hss
  have hj1 : (j + 1) * ss = j * ss + ss := by ring
  have := hs.ss1
  rw [hB, eval_app2 hA (e69 hs), ev_add (by bnd) (by bnd) (by bnd)]
  congr 1; ring

theorem e70 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n70.eval (envIS s a sa ss) = some (Sh.AS s a sa + 2 * ((8 * s.r + 1) * ss)) := by
  have hr := rFacts h
  have := stepNext h hs (nA := N.n68) (nB := N.n70) (j := 8 * s.r + 0) rfl (by omega) (by omega)
    (by rw [e68 h hs]; congr 2; ring)
  rw [this]; congr 2; ring
theorem e71 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n71.eval (envIS s a sa ss) = some (Sh.AS s a sa + 2 * ((8 * s.r + 2) * ss)) := by
  have hr := rFacts h
  have := stepNext h hs (nA := N.n70) (nB := N.n71) (j := 8 * s.r + 1) rfl (by omega) (by omega)
    (by rw [e70 h hs])
  rw [this]; congr 2; ring
theorem e72 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n72.eval (envIS s a sa ss) = some (Sh.AS s a sa + 2 * ((8 * s.r + 3) * ss)) := by
  have hr := rFacts h
  have := stepNext h hs (nA := N.n71) (nB := N.n72) (j := 8 * s.r + 2) rfl (by omega) (by omega)
    (by rw [e71 h hs])
  rw [this]; congr 2; ring
theorem e73 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n73.eval (envIS s a sa ss) = some (Sh.AS s a sa + 2 * ((8 * s.r + 4) * ss)) := by
  have hr := rFacts h
  have := stepNext h hs (nA := N.n72) (nB := N.n73) (j := 8 * s.r + 3) rfl (by omega) (by omega)
    (by rw [e72 h hs])
  rw [this]; congr 2; ring
theorem e74 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n74.eval (envIS s a sa ss) = some (Sh.AS s a sa + 2 * ((8 * s.r + 5) * ss)) := by
  have hr := rFacts h
  have := stepNext h hs (nA := N.n73) (nB := N.n74) (j := 8 * s.r + 4) rfl (by omega) (by omega)
    (by rw [e73 h hs])
  rw [this]; congr 2; ring
theorem e75 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n75.eval (envIS s a sa ss) = some (Sh.AS s a sa + 2 * ((8 * s.r + 6) * ss)) := by
  have hr := rFacts h
  have := stepNext h hs (nA := N.n74) (nB := N.n75) (j := 8 * s.r + 5) rfl (by omega) (by omega)
    (by rw [e74 h hs])
  rw [this]; congr 2; ring
theorem e76 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n76.eval (envIS s a sa ss) = some (Sh.AS s a sa + 2 * ((8 * s.r + 7) * ss)) := by
  have hr := rFacts h
  have := stepNext h hs (nA := N.n75) (nB := N.n76) (j := 8 * s.r + 6) rfl (by omega) (by omega)
    (by rw [e75 h hs])
  rw [this]; congr 2; ring

theorem eK {s : Sh} (h : PreW s) {a sa ss : ℤ} {nK : SymTerm} {c : ℤ}
    (hK : nK = .app2 (.ibin .add ⟨.s, .w64⟩) N.n41 (.const c)) (hc : 0 ≤ c) (hc7 : c ≤ 7) :
    nK.eval (envIS s a sa ss) = some (8 * s.r + c) := by
  have hr := rFacts h; have := h.toPreT.W2
  rw [hK, eval_app2 (e41 h a sa ss) (eval_const _), ev_add (by bnd) (by bnd) (by bnd)]

theorem e120 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n120.eval (envIS s a sa ss) = some (Sh.AS s a sa + 2 * ((8 * s.r + 1) * ss)) := by
  obtain ⟨hA, hr0, hrW, hss, hend⟩ := strFacts h hs
  have := stepLe (W := s.W) (j := 8 * s.r + 1) (by omega) hss
  exact strAddr (eK h (nK := N.n81) rfl (by norm_num) (by norm_num)) (e65 hs) (e63 h hs) rfl rfl rfl
    (by omega) (by have := h.toPreT.W2; omega) hss (by have := hs.ss1; omega) hA (by omega)
theorem e124 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n124.eval (envIS s a sa ss) = some (Sh.AS s a sa + 2 * ((8 * s.r + 2) * ss)) := by
  obtain ⟨hA, hr0, hrW, hss, hend⟩ := strFacts h hs
  have := stepLe (W := s.W) (j := 8 * s.r + 2) (by omega) hss
  exact strAddr (eK h (nK := N.n86) rfl (by norm_num) (by norm_num)) (e65 hs) (e63 h hs) rfl rfl rfl
    (by omega) (by have := h.toPreT.W2; omega) hss (by have := hs.ss1; omega) hA (by omega)
theorem e128 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n128.eval (envIS s a sa ss) = some (Sh.AS s a sa + 2 * ((8 * s.r + 3) * ss)) := by
  obtain ⟨hA, hr0, hrW, hss, hend⟩ := strFacts h hs
  have := stepLe (W := s.W) (j := 8 * s.r + 3) (by omega) hss
  exact strAddr (eK h (nK := N.n91) rfl (by norm_num) (by norm_num)) (e65 hs) (e63 h hs) rfl rfl rfl
    (by omega) (by have := h.toPreT.W2; omega) hss (by have := hs.ss1; omega) hA (by omega)
theorem e132 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n132.eval (envIS s a sa ss) = some (Sh.AS s a sa + 2 * ((8 * s.r + 4) * ss)) := by
  obtain ⟨hA, hr0, hrW, hss, hend⟩ := strFacts h hs
  have := stepLe (W := s.W) (j := 8 * s.r + 4) (by omega) hss
  exact strAddr (eK h (nK := N.n96) rfl (by norm_num) (by norm_num)) (e65 hs) (e63 h hs) rfl rfl rfl
    (by omega) (by have := h.toPreT.W2; omega) hss (by have := hs.ss1; omega) hA (by omega)
theorem e137 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n137.eval (envIS s a sa ss) = some (Sh.AS s a sa + 2 * ((8 * s.r + 5) * ss)) := by
  obtain ⟨hA, hr0, hrW, hss, hend⟩ := strFacts h hs
  have := stepLe (W := s.W) (j := 8 * s.r + 5) (by omega) hss
  exact strAddr (eK h (nK := N.n102) rfl (by norm_num) (by norm_num)) (e65 hs) (e63 h hs) rfl rfl rfl
    (by omega) (by have := h.toPreT.W2; omega) hss (by have := hs.ss1; omega) hA (by omega)
theorem e141 {s : Sh} (h : PreW s) {a sa ss : ℤ} (hs : PreS s a sa ss) :
    N.n141.eval (envIS s a sa ss) = some (Sh.AS s a sa + 2 * ((8 * s.r + 6) * ss)) := by
  obtain ⟨hA, hr0, hrW, hss, hend⟩ := strFacts h hs
  have := stepLe (W := s.W) (j := 8 * s.r + 6) (by omega) hss
  exact strAddr (eK h (nK := N.n108) rfl (by norm_num) (by norm_num)) (e65 hs) (e63 h hs) rfl rfl rfl
    (by omega) (by have := h.toPreT.W2; omega) hss (by have := hs.ss1; omega) hA (by omega)

end Sol.UsB
