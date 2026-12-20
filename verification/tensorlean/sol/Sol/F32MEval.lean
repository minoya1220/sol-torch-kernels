import Sol.F32MNodes
import Sol.F32SEval

/-! # Address facts for the fp32 two-input kernel with a contiguous first input and a strided second

The output addresses, guards and first input's reads are terms of the contiguous two-input kernel
(`F32Eval.lean`), with the first input's pointer and row stride from the shape (`t`, `rfl`); the second
input's reads are terms of the strided one-input kernel (`F32SEval.lean`) under the second input's
pointer, row stride and element step (`u`, `rfl`). -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.F32M
open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A PreT PreW qW rFacts ptrFacts envI)
open Sol.F32S (envIS PreS Sh.AS)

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

theorem t0 (s : Sh) (b sb ssb : ℤ) : N.n0.eval (envIM s b sb ssb) = F32.N.n0.eval (envI s) := rfl
theorem t1 (s : Sh) (b sb ssb : ℤ) : N.n1.eval (envIM s b sb ssb) = F32.N.n1.eval (envI s) := rfl
theorem t2 (s : Sh) (b sb ssb : ℤ) : N.n2.eval (envIM s b sb ssb) = F32.N.n2.eval (envI s) := rfl
theorem t3 (s : Sh) (b sb ssb : ℤ) : N.n3.eval (envIM s b sb ssb) = F32.N.n3.eval (envI s) := rfl
theorem t4 (s : Sh) (b sb ssb : ℤ) : N.n4.eval (envIM s b sb ssb) = F32.N.n4.eval (envI s) := rfl
theorem t5 (s : Sh) (b sb ssb : ℤ) : N.n5.eval (envIM s b sb ssb) = F32.N.n5.eval (envI s) := rfl
theorem t6 (s : Sh) (b sb ssb : ℤ) : N.n6.eval (envIM s b sb ssb) = F32.N.n6.eval (envI s) := rfl
theorem t7 (s : Sh) (b sb ssb : ℤ) : N.n7.eval (envIM s b sb ssb) = F32.N.n7.eval (envI s) := rfl
theorem t8 (s : Sh) (b sb ssb : ℤ) : N.n8.eval (envIM s b sb ssb) = F32.N.n8.eval (envI s) := rfl
theorem t9 (s : Sh) (b sb ssb : ℤ) : N.n9.eval (envIM s b sb ssb) = F32.N.n9.eval (envI s) := rfl
theorem t10 (s : Sh) (b sb ssb : ℤ) : N.n10.eval (envIM s b sb ssb) = F32.N.n10.eval (envI s) := rfl
theorem t11 (s : Sh) (b sb ssb : ℤ) : N.n11.eval (envIM s b sb ssb) = F32.N.n11.eval (envI s) := rfl
theorem t12 (s : Sh) (b sb ssb : ℤ) : N.n12.eval (envIM s b sb ssb) = F32.N.n12.eval (envI s) := rfl
theorem t13 (s : Sh) (b sb ssb : ℤ) : N.n13.eval (envIM s b sb ssb) = F32.N.n13.eval (envI s) := rfl
theorem t14 (s : Sh) (b sb ssb : ℤ) : N.n14.eval (envIM s b sb ssb) = F32.N.n14.eval (envI s) := rfl
theorem t15 (s : Sh) (b sb ssb : ℤ) : N.n15.eval (envIM s b sb ssb) = F32.N.n15.eval (envI s) := rfl
theorem t16 (s : Sh) (b sb ssb : ℤ) : N.n16.eval (envIM s b sb ssb) = F32.N.n16.eval (envI s) := rfl
theorem t17 (s : Sh) (b sb ssb : ℤ) : N.n17.eval (envIM s b sb ssb) = F32.N.n17.eval (envI s) := rfl
theorem t18 (s : Sh) (b sb ssb : ℤ) : N.n18.eval (envIM s b sb ssb) = F32.N.n18.eval (envI s) := rfl
theorem t19 (s : Sh) (b sb ssb : ℤ) : N.n19.eval (envIM s b sb ssb) = F32.N.n19.eval (envI s) := rfl
theorem t20 (s : Sh) (b sb ssb : ℤ) : N.n20.eval (envIM s b sb ssb) = F32.N.n20.eval (envI s) := rfl
theorem t21 (s : Sh) (b sb ssb : ℤ) : N.n21.eval (envIM s b sb ssb) = F32.N.n21.eval (envI s) := rfl
theorem t22 (s : Sh) (b sb ssb : ℤ) : N.n22.eval (envIM s b sb ssb) = F32.N.n22.eval (envI s) := rfl
theorem t23 (s : Sh) (b sb ssb : ℤ) : N.n23.eval (envIM s b sb ssb) = F32.N.n23.eval (envI s) := rfl
theorem t24 (s : Sh) (b sb ssb : ℤ) : N.n24.eval (envIM s b sb ssb) = F32.N.n24.eval (envI s) := rfl
theorem t25 (s : Sh) (b sb ssb : ℤ) : N.n25.eval (envIM s b sb ssb) = F32.N.n25.eval (envI s) := rfl
theorem t26 (s : Sh) (b sb ssb : ℤ) : N.n26.eval (envIM s b sb ssb) = F32.N.n26.eval (envI s) := rfl
theorem t27 (s : Sh) (b sb ssb : ℤ) : N.n27.eval (envIM s b sb ssb) = F32.N.n27.eval (envI s) := rfl
theorem t28 (s : Sh) (b sb ssb : ℤ) : N.n28.eval (envIM s b sb ssb) = F32.N.n28.eval (envI s) := rfl
theorem t29 (s : Sh) (b sb ssb : ℤ) : N.n29.eval (envIM s b sb ssb) = F32.N.n29.eval (envI s) := rfl
theorem t30 (s : Sh) (b sb ssb : ℤ) : N.n30.eval (envIM s b sb ssb) = F32.N.n30.eval (envI s) := rfl
theorem t31 (s : Sh) (b sb ssb : ℤ) : N.n31.eval (envIM s b sb ssb) = F32.N.n31.eval (envI s) := rfl
theorem t32 (s : Sh) (b sb ssb : ℤ) : N.n32.eval (envIM s b sb ssb) = F32.N.n32.eval (envI s) := rfl
theorem t33 (s : Sh) (b sb ssb : ℤ) : N.n33.eval (envIM s b sb ssb) = F32.N.n33.eval (envI s) := rfl
theorem t34 (s : Sh) (b sb ssb : ℤ) : N.n34.eval (envIM s b sb ssb) = F32.N.n34.eval (envI s) := rfl
theorem t35 (s : Sh) (b sb ssb : ℤ) : N.n35.eval (envIM s b sb ssb) = F32.N.n35.eval (envI s) := rfl
theorem t36 (s : Sh) (b sb ssb : ℤ) : N.n36.eval (envIM s b sb ssb) = F32.N.n36.eval (envI s) := rfl
theorem t37 (s : Sh) (b sb ssb : ℤ) : N.n37.eval (envIM s b sb ssb) = F32.N.n37.eval (envI s) := rfl
theorem t38 (s : Sh) (b sb ssb : ℤ) : N.n38.eval (envIM s b sb ssb) = F32.N.n38.eval (envI s) := rfl
theorem t39 (s : Sh) (b sb ssb : ℤ) : N.n39.eval (envIM s b sb ssb) = F32.N.n39.eval (envI s) := rfl
theorem t40 (s : Sh) (b sb ssb : ℤ) : N.n40.eval (envIM s b sb ssb) = F32.N.n40.eval (envI s) := rfl
theorem t41 (s : Sh) (b sb ssb : ℤ) : N.n41.eval (envIM s b sb ssb) = F32.N.n41.eval (envI s) := rfl
theorem t42 (s : Sh) (b sb ssb : ℤ) : N.n42.eval (envIM s b sb ssb) = F32.N.n42.eval (envI s) := rfl
theorem t43 (s : Sh) (b sb ssb : ℤ) : N.n43.eval (envIM s b sb ssb) = F32.N.n43.eval (envI s) := rfl
theorem t44 (s : Sh) (b sb ssb : ℤ) : N.n44.eval (envIM s b sb ssb) = F32.N.n44.eval (envI s) := rfl
theorem t45 (s : Sh) (b sb ssb : ℤ) : N.n45.eval (envIM s b sb ssb) = F32.N.n45.eval (envI s) := rfl
theorem t46 (s : Sh) (b sb ssb : ℤ) : N.n46.eval (envIM s b sb ssb) = F32.N.n46.eval (envI s) := rfl
theorem t47 (s : Sh) (b sb ssb : ℤ) : N.n47.eval (envIM s b sb ssb) = F32.N.n47.eval (envI s) := rfl
theorem t48 (s : Sh) (b sb ssb : ℤ) : N.n48.eval (envIM s b sb ssb) = F32.N.n48.eval (envI s) := rfl
theorem t49 (s : Sh) (b sb ssb : ℤ) : N.n49.eval (envIM s b sb ssb) = F32.N.n49.eval (envI s) := rfl
theorem t50 (s : Sh) (b sb ssb : ℤ) : N.n50.eval (envIM s b sb ssb) = F32.N.n50.eval (envI s) := rfl
theorem t51 (s : Sh) (b sb ssb : ℤ) : N.n51.eval (envIM s b sb ssb) = F32.N.n51.eval (envI s) := rfl
theorem t52 (s : Sh) (b sb ssb : ℤ) : N.n52.eval (envIM s b sb ssb) = F32.N.n52.eval (envI s) := rfl
theorem t53 (s : Sh) (b sb ssb : ℤ) : N.n53.eval (envIM s b sb ssb) = F32.N.n53.eval (envI s) := rfl
theorem t54 (s : Sh) (b sb ssb : ℤ) : N.n54.eval (envIM s b sb ssb) = F32.N.n54.eval (envI s) := rfl
theorem t55 (s : Sh) (b sb ssb : ℤ) : N.n55.eval (envIM s b sb ssb) = F32.N.n55.eval (envI s) := rfl
theorem t56 (s : Sh) (b sb ssb : ℤ) : N.n56.eval (envIM s b sb ssb) = F32.N.n64.eval (envI s) := rfl
theorem t57 (s : Sh) (b sb ssb : ℤ) : N.n57.eval (envIM s b sb ssb) = F32.N.n65.eval (envI s) := rfl
theorem t58 (s : Sh) (b sb ssb : ℤ) : N.n58.eval (envIM s b sb ssb) = F32.N.n66.eval (envI s) := rfl
theorem t59 (s : Sh) (b sb ssb : ℤ) : N.n59.eval (envIM s b sb ssb) = F32.N.n67.eval (envI s) := rfl
theorem t60 (s : Sh) (b sb ssb : ℤ) : N.n60.eval (envIM s b sb ssb) = F32.N.n68.eval (envI s) := rfl
theorem t61 (s : Sh) (b sb ssb : ℤ) : N.n61.eval (envIM s b sb ssb) = F32.N.n69.eval (envI s) := rfl
theorem t62 (s : Sh) (b sb ssb : ℤ) : N.n62.eval (envIM s b sb ssb) = F32.N.n70.eval (envI s) := rfl
theorem t63 (s : Sh) (b sb ssb : ℤ) : N.n63.eval (envIM s b sb ssb) = F32.N.n71.eval (envI s) := rfl
theorem t78 (s : Sh) (b sb ssb : ℤ) : N.n78.eval (envIM s b sb ssb) = F32.N.n73.eval (envI s) := rfl
theorem t79 (s : Sh) (b sb ssb : ℤ) : N.n79.eval (envIM s b sb ssb) = F32.N.n74.eval (envI s) := rfl
theorem t80 (s : Sh) (b sb ssb : ℤ) : N.n80.eval (envIM s b sb ssb) = F32.N.n75.eval (envI s) := rfl
theorem t81 (s : Sh) (b sb ssb : ℤ) : N.n81.eval (envIM s b sb ssb) = F32.N.n76.eval (envI s) := rfl
theorem t82 (s : Sh) (b sb ssb : ℤ) : N.n82.eval (envIM s b sb ssb) = F32.N.n77.eval (envI s) := rfl
theorem t83 (s : Sh) (b sb ssb : ℤ) : N.n83.eval (envIM s b sb ssb) = F32.N.n78.eval (envI s) := rfl
theorem t84 (s : Sh) (b sb ssb : ℤ) : N.n84.eval (envIM s b sb ssb) = F32.N.n79.eval (envI s) := rfl
theorem t85 (s : Sh) (b sb ssb : ℤ) : N.n85.eval (envIM s b sb ssb) = F32.N.n80.eval (envI s) := rfl
theorem t86 (s : Sh) (b sb ssb : ℤ) : N.n86.eval (envIM s b sb ssb) = F32.N.n81.eval (envI s) := rfl
theorem t87 (s : Sh) (b sb ssb : ℤ) : N.n87.eval (envIM s b sb ssb) = F32.N.n82.eval (envI s) := rfl
theorem t88 (s : Sh) (b sb ssb : ℤ) : N.n88.eval (envIM s b sb ssb) = F32.N.n83.eval (envI s) := rfl
theorem t89 (s : Sh) (b sb ssb : ℤ) : N.n89.eval (envIM s b sb ssb) = F32.N.n84.eval (envI s) := rfl
theorem t90 (s : Sh) (b sb ssb : ℤ) : N.n90.eval (envIM s b sb ssb) = F32.N.n85.eval (envI s) := rfl
theorem t91 (s : Sh) (b sb ssb : ℤ) : N.n91.eval (envIM s b sb ssb) = F32.N.n86.eval (envI s) := rfl
theorem t92 (s : Sh) (b sb ssb : ℤ) : N.n92.eval (envIM s b sb ssb) = F32.N.n87.eval (envI s) := rfl
theorem t93 (s : Sh) (b sb ssb : ℤ) : N.n93.eval (envIM s b sb ssb) = F32.N.n88.eval (envI s) := rfl
theorem t94 (s : Sh) (b sb ssb : ℤ) : N.n94.eval (envIM s b sb ssb) = F32.N.n89.eval (envI s) := rfl
theorem t95 (s : Sh) (b sb ssb : ℤ) : N.n95.eval (envIM s b sb ssb) = F32.N.n90.eval (envI s) := rfl
theorem t96 (s : Sh) (b sb ssb : ℤ) : N.n96.eval (envIM s b sb ssb) = F32.N.n91.eval (envI s) := rfl
theorem t97 (s : Sh) (b sb ssb : ℤ) : N.n97.eval (envIM s b sb ssb) = F32.N.n92.eval (envI s) := rfl
theorem t101 (s : Sh) (b sb ssb : ℤ) : N.n101.eval (envIM s b sb ssb) = F32.N.n94.eval (envI s) := rfl
theorem t105 (s : Sh) (b sb ssb : ℤ) : N.n105.eval (envIM s b sb ssb) = F32.N.n95.eval (envI s) := rfl
theorem t106 (s : Sh) (b sb ssb : ℤ) : N.n106.eval (envIM s b sb ssb) = F32.N.n96.eval (envI s) := rfl
theorem u64 (s : Sh) (b sb ssb : ℤ) : N.n64.eval (envIM s b sb ssb) = F32S.N.n55.eval (envIS s b sb ssb) := rfl
theorem u65 (s : Sh) (b sb ssb : ℤ) : N.n65.eval (envIM s b sb ssb) = F32S.N.n56.eval (envIS s b sb ssb) := rfl
theorem u66 (s : Sh) (b sb ssb : ℤ) : N.n66.eval (envIM s b sb ssb) = F32S.N.n57.eval (envIS s b sb ssb) := rfl
theorem u67 (s : Sh) (b sb ssb : ℤ) : N.n67.eval (envIM s b sb ssb) = F32S.N.n58.eval (envIS s b sb ssb) := rfl
theorem u68 (s : Sh) (b sb ssb : ℤ) : N.n68.eval (envIM s b sb ssb) = F32S.N.n59.eval (envIS s b sb ssb) := rfl
theorem u69 (s : Sh) (b sb ssb : ℤ) : N.n69.eval (envIM s b sb ssb) = F32S.N.n60.eval (envIS s b sb ssb) := rfl
theorem u70 (s : Sh) (b sb ssb : ℤ) : N.n70.eval (envIM s b sb ssb) = F32S.N.n61.eval (envIS s b sb ssb) := rfl
theorem u71 (s : Sh) (b sb ssb : ℤ) : N.n71.eval (envIM s b sb ssb) = F32S.N.n62.eval (envIS s b sb ssb) := rfl
theorem u72 (s : Sh) (b sb ssb : ℤ) : N.n72.eval (envIM s b sb ssb) = F32S.N.n63.eval (envIS s b sb ssb) := rfl
theorem u73 (s : Sh) (b sb ssb : ℤ) : N.n73.eval (envIM s b sb ssb) = F32S.N.n64.eval (envIS s b sb ssb) := rfl
theorem u74 (s : Sh) (b sb ssb : ℤ) : N.n74.eval (envIM s b sb ssb) = F32S.N.n65.eval (envIS s b sb ssb) := rfl
theorem u75 (s : Sh) (b sb ssb : ℤ) : N.n75.eval (envIM s b sb ssb) = F32S.N.n66.eval (envIS s b sb ssb) := rfl
theorem u76 (s : Sh) (b sb ssb : ℤ) : N.n76.eval (envIM s b sb ssb) = F32S.N.n67.eval (envIS s b sb ssb) := rfl
theorem u77 (s : Sh) (b sb ssb : ℤ) : N.n77.eval (envIM s b sb ssb) = F32S.N.n68.eval (envIS s b sb ssb) := rfl
theorem u98 (s : Sh) (b sb ssb : ℤ) : N.n98.eval (envIM s b sb ssb) = F32S.N.n88.eval (envIS s b sb ssb) := rfl
theorem u99 (s : Sh) (b sb ssb : ℤ) : N.n99.eval (envIM s b sb ssb) = F32S.N.n89.eval (envIS s b sb ssb) := rfl
theorem u100 (s : Sh) (b sb ssb : ℤ) : N.n100.eval (envIM s b sb ssb) = F32S.N.n90.eval (envIS s b sb ssb) := rfl
theorem u102 (s : Sh) (b sb ssb : ℤ) : N.n102.eval (envIM s b sb ssb) = F32S.N.n92.eval (envIS s b sb ssb) := rfl
theorem u103 (s : Sh) (b sb ssb : ℤ) : N.n103.eval (envIM s b sb ssb) = F32S.N.n93.eval (envIS s b sb ssb) := rfl
theorem u104 (s : Sh) (b sb ssb : ℤ) : N.n104.eval (envIM s b sb ssb) = F32S.N.n94.eval (envIS s b sb ssb) := rfl
theorem u107 (s : Sh) (b sb ssb : ℤ) : N.n107.eval (envIM s b sb ssb) = F32S.N.n96.eval (envIS s b sb ssb) := rfl
theorem u108 (s : Sh) (b sb ssb : ℤ) : N.n108.eval (envIM s b sb ssb) = F32S.N.n97.eval (envIS s b sb ssb) := rfl
theorem u109 (s : Sh) (b sb ssb : ℤ) : N.n109.eval (envIM s b sb ssb) = F32S.N.n98.eval (envIS s b sb ssb) := rfl

theorem e6 {s : Sh} (h : PreT s) (b sb ssb : ℤ) : N.n6.eval (envIM s b sb ssb) = some (if s.T ≤ s.t then 1 else 0) :=
  (t6 s b sb ssb).trans (F32.e6 h)
theorem e26 {s : Sh} (h : PreT s) (b sb ssb : ℤ) : N.n26.eval (envIM s b sb ssb) = some (s.q) :=
  (t26 s b sb ssb).trans (F32.e26 h)
theorem e39 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n39.eval (envIM s b sb ssb) = some (4 * s.r) :=
  (t39 s b sb ssb).trans (F32.e39 h)
theorem e45 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n45.eval (envIM s b sb ssb) = some (if s.n < 4 * s.r + 4 then 1 else 0) :=
  (t45 s b sb ssb).trans (F32.e45 h)
theorem e52 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n52.eval (envIM s b sb ssb) = some (s.A + 16 * s.r) :=
  (t52 s b sb ssb).trans (F32.e52 h)
theorem e55 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n55.eval (envIM s b sb ssb) = some (0) :=
  (t55 s b sb ssb).trans (F32.e55 h)
theorem e56 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n56.eval (envIM s b sb ssb) = some (s.P + 16 * s.r) :=
  (t56 s b sb ssb).trans (F32.e64 h)
theorem e59 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n59.eval (envIM s b sb ssb) = some (s.P + 16 * s.r) :=
  (t59 s b sb ssb).trans (F32.e67 h)
theorem e60 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n60.eval (envIM s b sb ssb) = some ((s.P + 16 * s.r) + 4) :=
  (t60 s b sb ssb).trans (F32.e68 h)
theorem e61 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n61.eval (envIM s b sb ssb) = some ((s.P + 16 * s.r) + 8) :=
  (t61 s b sb ssb).trans (F32.e69 h)
theorem e62 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n62.eval (envIM s b sb ssb) = some ((s.P + 16 * s.r) + 12) :=
  (t62 s b sb ssb).trans (F32.e70 h)
theorem e63 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n63.eval (envIM s b sb ssb) = some ((s.A + 16 * s.r) + 8) :=
  (t63 s b sb ssb).trans (F32.e71 h)
theorem e79 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n79.eval (envIM s b sb ssb) = some (if s.n ≤ 4 * s.r then 1 else 0) :=
  (t79 s b sb ssb).trans (F32.e74 h)
theorem e84 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n84.eval (envIM s b sb ssb) = some (if s.n ≤ 4 * s.r + 1 then 1 else 0) :=
  (t84 s b sb ssb).trans (F32.e79 h)
theorem e89 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n89.eval (envIM s b sb ssb) = some (if s.n ≤ 4 * s.r + 2 then 1 else 0) :=
  (t89 s b sb ssb).trans (F32.e84 h)
theorem e95 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n95.eval (envIM s b sb ssb) = some (if s.n ≤ 4 * s.r + 3 then 1 else 0) :=
  (t95 s b sb ssb).trans (F32.e90 h)
theorem e96 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n96.eval (envIM s b sb ssb) = some ((s.P + 16 * s.r) + 4) :=
  (t96 s b sb ssb).trans (F32.e91 h)
theorem e97 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n97.eval (envIM s b sb ssb) = some ((s.A + 16 * s.r) + 4) :=
  (t97 s b sb ssb).trans (F32.e92 h)
theorem e101 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n101.eval (envIM s b sb ssb) = some ((s.P + 16 * s.r) + 8) :=
  (t101 s b sb ssb).trans (F32.e94 h)
theorem e105 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n105.eval (envIM s b sb ssb) = some ((s.P + 16 * s.r) + 12) :=
  (t105 s b sb ssb).trans (F32.e95 h)
theorem e106 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n106.eval (envIM s b sb ssb) = some ((s.A + 16 * s.r) + 12) :=
  (t106 s b sb ssb).trans (F32.e96 h)

theorem e73 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n73.eval (envIM s b sb ssb) = some (Sh.AS s b sb + 4 * ((4 * s.r) * ssb)) :=
  (u73 s b sb ssb).trans (F32S.e64 h hs)
theorem e75 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n75.eval (envIM s b sb ssb) = some (Sh.AS s b sb + 4 * ((4 * s.r + 1) * ssb)) :=
  (u75 s b sb ssb).trans (F32S.e66 h hs)
theorem e76 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n76.eval (envIM s b sb ssb) = some (Sh.AS s b sb + 4 * ((4 * s.r + 2) * ssb)) :=
  (u76 s b sb ssb).trans (F32S.e67 h hs)
theorem e77 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n77.eval (envIM s b sb ssb) = some (Sh.AS s b sb + 4 * ((4 * s.r + 3) * ssb)) :=
  (u77 s b sb ssb).trans (F32S.e68 h hs)
theorem e100 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n100.eval (envIM s b sb ssb) = some (Sh.AS s b sb + 4 * ((4 * s.r + 1) * ssb)) :=
  (u100 s b sb ssb).trans (F32S.e90 h hs)
theorem e104 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n104.eval (envIM s b sb ssb) = some (Sh.AS s b sb + 4 * ((4 * s.r + 2) * ssb)) :=
  (u104 s b sb ssb).trans (F32S.e94 h hs)
theorem e109 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n109.eval (envIM s b sb ssb) = some (Sh.AS s b sb + 4 * ((4 * s.r + 3) * ssb)) :=
  (u109 s b sb ssb).trans (F32S.e98 h hs)

end Sol.F32M
