import Sol.F32TNodes
import Sol.F32Eval

/-! # Address facts for the fp32 three-input kernel, from the two-input kernel's

The three-input kernel computes its addresses with the same instructions as the two-input kernel, on
its own parameter offsets, with one more input `c` handled like `b`. A three-input shape `S` gives two
two-input shapes: `S.ab` (inputs `a`, `b`) and `S.ac` (inputs `a`, `c`). Each three-input address and
guard term, valued at its offsets, evaluates exactly like the two-input kernel's term for the same
quantity under one of them, by unfolding (`rfl`), so the two-input kernel's lemmas carry over. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.F32T
open Sol.F32

structure Sh3 where
  cx : ℤ
  tid : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  o : ℤ
  n : ℤ
  W : ℤ
  T : ℤ
  sa : ℤ
  sb : ℤ
  sc : ℤ
  so : ℤ

/-- The two-input shape with inputs `a` and `b`. -/
def Sh3.ab (S : Sh3) : Sh := ⟨S.cx, S.tid, S.a, S.b, S.o, S.n, S.W, S.T, S.sa, S.sb, S.so⟩
/-- The two-input shape with inputs `a` and `c`. -/
def Sh3.ac (S : Sh3) : Sh := ⟨S.cx, S.tid, S.a, S.c, S.o, S.n, S.W, S.T, S.sa, S.sc, S.so⟩
/-- The start of the third input's row. -/
def Sh3.C (S : Sh3) : ℤ := S.ac.B

/-- The three-input kernel's integer valuation: parameters at its own offsets. -/
def envIT (S : Sh3) : Var → Option ℤ
  | .tid => some S.tid
  | .sreg .ctaidX => some S.cx
  | .param 0 .w64 => some S.a
  | .param 8 .w64 => some S.b
  | .param 16 .w64 => some S.c
  | .param 24 .w64 => some S.o
  | .param 32 .w32 => some S.n
  | .param 36 .w32 => some S.W
  | .param 40 .w32 => some S.T
  | .param 48 .w32 => some S.sa
  | .param 52 .w32 => some S.sb
  | .param 56 .w32 => some S.sc
  | .param 60 .w32 => some S.so
  | _ => none

/-! Each term evaluates like the two-input kernel's term for the same quantity. -/
theorem t0 (S : Sh3) : N.n0.eval (envIT S) = F32.N.n0.eval (envI S.ab) := rfl
theorem t1 (S : Sh3) : N.n1.eval (envIT S) = F32.N.n1.eval (envI S.ab) := rfl
theorem t2 (S : Sh3) : N.n2.eval (envIT S) = F32.N.n2.eval (envI S.ab) := rfl
theorem t3 (S : Sh3) : N.n3.eval (envIT S) = F32.N.n3.eval (envI S.ab) := rfl
theorem t4 (S : Sh3) : N.n4.eval (envIT S) = F32.N.n4.eval (envI S.ab) := rfl
theorem t5 (S : Sh3) : N.n5.eval (envIT S) = F32.N.n5.eval (envI S.ab) := rfl
theorem t6 (S : Sh3) : N.n6.eval (envIT S) = F32.N.n6.eval (envI S.ab) := rfl
theorem t7 (S : Sh3) : N.n7.eval (envIT S) = F32.N.n7.eval (envI S.ab) := rfl
theorem t8 (S : Sh3) : N.n8.eval (envIT S) = F32.N.n8.eval (envI S.ab) := rfl
theorem t9 (S : Sh3) : N.n9.eval (envIT S) = F32.N.n9.eval (envI S.ab) := rfl
theorem t10 (S : Sh3) : N.n10.eval (envIT S) = F32.N.n10.eval (envI S.ab) := rfl
theorem t11 (S : Sh3) : N.n11.eval (envIT S) = F32.N.n11.eval (envI S.ab) := rfl
theorem t12 (S : Sh3) : N.n12.eval (envIT S) = F32.N.n12.eval (envI S.ab) := rfl
theorem t13 (S : Sh3) : N.n13.eval (envIT S) = F32.N.n13.eval (envI S.ab) := rfl
theorem t14 (S : Sh3) : N.n14.eval (envIT S) = F32.N.n14.eval (envI S.ab) := rfl
theorem t15 (S : Sh3) : N.n15.eval (envIT S) = F32.N.n15.eval (envI S.ab) := rfl
theorem t16 (S : Sh3) : N.n16.eval (envIT S) = F32.N.n16.eval (envI S.ab) := rfl
theorem t17 (S : Sh3) : N.n17.eval (envIT S) = F32.N.n17.eval (envI S.ab) := rfl
theorem t18 (S : Sh3) : N.n18.eval (envIT S) = F32.N.n18.eval (envI S.ab) := rfl
theorem t19 (S : Sh3) : N.n19.eval (envIT S) = F32.N.n19.eval (envI S.ab) := rfl
theorem t20 (S : Sh3) : N.n20.eval (envIT S) = F32.N.n20.eval (envI S.ab) := rfl
theorem t21 (S : Sh3) : N.n21.eval (envIT S) = F32.N.n21.eval (envI S.ab) := rfl
theorem t22 (S : Sh3) : N.n22.eval (envIT S) = F32.N.n22.eval (envI S.ab) := rfl
theorem t23 (S : Sh3) : N.n23.eval (envIT S) = F32.N.n23.eval (envI S.ab) := rfl
theorem t24 (S : Sh3) : N.n24.eval (envIT S) = F32.N.n24.eval (envI S.ab) := rfl
theorem t25 (S : Sh3) : N.n25.eval (envIT S) = F32.N.n25.eval (envI S.ab) := rfl
theorem t26 (S : Sh3) : N.n26.eval (envIT S) = F32.N.n26.eval (envI S.ab) := rfl
theorem t27 (S : Sh3) : N.n27.eval (envIT S) = F32.N.n27.eval (envI S.ab) := rfl
theorem t28 (S : Sh3) : N.n28.eval (envIT S) = F32.N.n28.eval (envI S.ab) := rfl
theorem t29 (S : Sh3) : N.n29.eval (envIT S) = F32.N.n29.eval (envI S.ab) := rfl
theorem t30 (S : Sh3) : N.n30.eval (envIT S) = F32.N.n30.eval (envI S.ab) := rfl
theorem t31 (S : Sh3) : N.n31.eval (envIT S) = F32.N.n31.eval (envI S.ab) := rfl
theorem t32 (S : Sh3) : N.n32.eval (envIT S) = F32.N.n32.eval (envI S.ab) := rfl
theorem t33 (S : Sh3) : N.n33.eval (envIT S) = F32.N.n33.eval (envI S.ab) := rfl
theorem t34 (S : Sh3) : N.n34.eval (envIT S) = F32.N.n34.eval (envI S.ab) := rfl
theorem t35 (S : Sh3) : N.n35.eval (envIT S) = F32.N.n35.eval (envI S.ab) := rfl
theorem t36 (S : Sh3) : N.n36.eval (envIT S) = F32.N.n36.eval (envI S.ab) := rfl
theorem t37 (S : Sh3) : N.n37.eval (envIT S) = F32.N.n37.eval (envI S.ab) := rfl
theorem t38 (S : Sh3) : N.n38.eval (envIT S) = F32.N.n38.eval (envI S.ab) := rfl
theorem t39 (S : Sh3) : N.n39.eval (envIT S) = F32.N.n39.eval (envI S.ab) := rfl
theorem t40 (S : Sh3) : N.n40.eval (envIT S) = F32.N.n40.eval (envI S.ab) := rfl
theorem t41 (S : Sh3) : N.n41.eval (envIT S) = F32.N.n41.eval (envI S.ab) := rfl
theorem t42 (S : Sh3) : N.n42.eval (envIT S) = F32.N.n42.eval (envI S.ab) := rfl
theorem t43 (S : Sh3) : N.n43.eval (envIT S) = F32.N.n43.eval (envI S.ab) := rfl
theorem t44 (S : Sh3) : N.n44.eval (envIT S) = F32.N.n44.eval (envI S.ab) := rfl
theorem t45 (S : Sh3) : N.n45.eval (envIT S) = F32.N.n45.eval (envI S.ab) := rfl
theorem t46 (S : Sh3) : N.n46.eval (envIT S) = F32.N.n46.eval (envI S.ab) := rfl
theorem t47 (S : Sh3) : N.n47.eval (envIT S) = F32.N.n47.eval (envI S.ab) := rfl
theorem t48 (S : Sh3) : N.n48.eval (envIT S) = F32.N.n48.eval (envI S.ab) := rfl
theorem t49 (S : Sh3) : N.n49.eval (envIT S) = F32.N.n49.eval (envI S.ab) := rfl
theorem t50 (S : Sh3) : N.n50.eval (envIT S) = F32.N.n50.eval (envI S.ab) := rfl
theorem t51 (S : Sh3) : N.n51.eval (envIT S) = F32.N.n51.eval (envI S.ab) := rfl
theorem t52 (S : Sh3) : N.n52.eval (envIT S) = F32.N.n52.eval (envI S.ab) := rfl
theorem t53 (S : Sh3) : N.n53.eval (envIT S) = F32.N.n53.eval (envI S.ab) := rfl
theorem t54 (S : Sh3) : N.n54.eval (envIT S) = F32.N.n54.eval (envI S.ab) := rfl
theorem t55 (S : Sh3) : N.n55.eval (envIT S) = F32.N.n55.eval (envI S.ab) := rfl
theorem t56 (S : Sh3) : N.n56.eval (envIT S) = F32.N.n56.eval (envI S.ab) := rfl
theorem t57 (S : Sh3) : N.n57.eval (envIT S) = F32.N.n57.eval (envI S.ab) := rfl
theorem t58 (S : Sh3) : N.n58.eval (envIT S) = F32.N.n58.eval (envI S.ab) := rfl
theorem t59 (S : Sh3) : N.n59.eval (envIT S) = F32.N.n59.eval (envI S.ab) := rfl
theorem t60 (S : Sh3) : N.n60.eval (envIT S) = F32.N.n60.eval (envI S.ab) := rfl
theorem t61 (S : Sh3) : N.n61.eval (envIT S) = F32.N.n61.eval (envI S.ab) := rfl
theorem t62 (S : Sh3) : N.n62.eval (envIT S) = F32.N.n62.eval (envI S.ab) := rfl
theorem t63 (S : Sh3) : N.n63.eval (envIT S) = F32.N.n63.eval (envI S.ab) := rfl
theorem t64 (S : Sh3) : N.n64.eval (envIT S) = F32.N.n56.eval (envI S.ac) := rfl
theorem t65 (S : Sh3) : N.n65.eval (envIT S) = F32.N.n57.eval (envI S.ac) := rfl
theorem t66 (S : Sh3) : N.n66.eval (envIT S) = F32.N.n58.eval (envI S.ac) := rfl
theorem t67 (S : Sh3) : N.n67.eval (envIT S) = F32.N.n59.eval (envI S.ac) := rfl
theorem t68 (S : Sh3) : N.n68.eval (envIT S) = F32.N.n60.eval (envI S.ac) := rfl
theorem t69 (S : Sh3) : N.n69.eval (envIT S) = F32.N.n61.eval (envI S.ac) := rfl
theorem t70 (S : Sh3) : N.n70.eval (envIT S) = F32.N.n62.eval (envI S.ac) := rfl
theorem t71 (S : Sh3) : N.n71.eval (envIT S) = F32.N.n63.eval (envI S.ac) := rfl
theorem t72 (S : Sh3) : N.n72.eval (envIT S) = F32.N.n64.eval (envI S.ab) := rfl
theorem t73 (S : Sh3) : N.n73.eval (envIT S) = F32.N.n65.eval (envI S.ab) := rfl
theorem t74 (S : Sh3) : N.n74.eval (envIT S) = F32.N.n66.eval (envI S.ab) := rfl
theorem t75 (S : Sh3) : N.n75.eval (envIT S) = F32.N.n67.eval (envI S.ab) := rfl
theorem t76 (S : Sh3) : N.n76.eval (envIT S) = F32.N.n68.eval (envI S.ab) := rfl
theorem t77 (S : Sh3) : N.n77.eval (envIT S) = F32.N.n69.eval (envI S.ab) := rfl
theorem t78 (S : Sh3) : N.n78.eval (envIT S) = F32.N.n70.eval (envI S.ab) := rfl
theorem t79 (S : Sh3) : N.n79.eval (envIT S) = F32.N.n71.eval (envI S.ab) := rfl
theorem t80 (S : Sh3) : N.n80.eval (envIT S) = F32.N.n72.eval (envI S.ab) := rfl
theorem t81 (S : Sh3) : N.n81.eval (envIT S) = F32.N.n72.eval (envI S.ac) := rfl
theorem t82 (S : Sh3) : N.n82.eval (envIT S) = F32.N.n73.eval (envI S.ab) := rfl
theorem t83 (S : Sh3) : N.n83.eval (envIT S) = F32.N.n74.eval (envI S.ab) := rfl
theorem t84 (S : Sh3) : N.n84.eval (envIT S) = F32.N.n75.eval (envI S.ab) := rfl
theorem t85 (S : Sh3) : N.n85.eval (envIT S) = F32.N.n76.eval (envI S.ab) := rfl
theorem t86 (S : Sh3) : N.n86.eval (envIT S) = F32.N.n77.eval (envI S.ab) := rfl
theorem t87 (S : Sh3) : N.n87.eval (envIT S) = F32.N.n78.eval (envI S.ab) := rfl
theorem t88 (S : Sh3) : N.n88.eval (envIT S) = F32.N.n79.eval (envI S.ab) := rfl
theorem t89 (S : Sh3) : N.n89.eval (envIT S) = F32.N.n80.eval (envI S.ab) := rfl
theorem t90 (S : Sh3) : N.n90.eval (envIT S) = F32.N.n81.eval (envI S.ab) := rfl
theorem t91 (S : Sh3) : N.n91.eval (envIT S) = F32.N.n82.eval (envI S.ab) := rfl
theorem t92 (S : Sh3) : N.n92.eval (envIT S) = F32.N.n83.eval (envI S.ab) := rfl
theorem t93 (S : Sh3) : N.n93.eval (envIT S) = F32.N.n84.eval (envI S.ab) := rfl
theorem t94 (S : Sh3) : N.n94.eval (envIT S) = F32.N.n85.eval (envI S.ab) := rfl
theorem t95 (S : Sh3) : N.n95.eval (envIT S) = F32.N.n86.eval (envI S.ab) := rfl
theorem t96 (S : Sh3) : N.n96.eval (envIT S) = F32.N.n87.eval (envI S.ab) := rfl
theorem t97 (S : Sh3) : N.n97.eval (envIT S) = F32.N.n88.eval (envI S.ab) := rfl
theorem t98 (S : Sh3) : N.n98.eval (envIT S) = F32.N.n89.eval (envI S.ab) := rfl
theorem t99 (S : Sh3) : N.n99.eval (envIT S) = F32.N.n90.eval (envI S.ab) := rfl
theorem t100 (S : Sh3) : N.n100.eval (envIT S) = F32.N.n91.eval (envI S.ab) := rfl
theorem t101 (S : Sh3) : N.n101.eval (envIT S) = F32.N.n92.eval (envI S.ab) := rfl
theorem t102 (S : Sh3) : N.n102.eval (envIT S) = F32.N.n93.eval (envI S.ab) := rfl
theorem t103 (S : Sh3) : N.n103.eval (envIT S) = F32.N.n93.eval (envI S.ac) := rfl
theorem t104 (S : Sh3) : N.n104.eval (envIT S) = F32.N.n94.eval (envI S.ab) := rfl
theorem t105 (S : Sh3) : N.n105.eval (envIT S) = F32.N.n95.eval (envI S.ab) := rfl
theorem t106 (S : Sh3) : N.n106.eval (envIT S) = F32.N.n96.eval (envI S.ab) := rfl
theorem t107 (S : Sh3) : N.n107.eval (envIT S) = F32.N.n97.eval (envI S.ab) := rfl
theorem t108 (S : Sh3) : N.n108.eval (envIT S) = F32.N.n97.eval (envI S.ac) := rfl

/-! The two-input kernel's evaluation lemmas, carried over. -/
theorem e2 {S : Sh3} (h : PreT S.ab) : N.n2.eval (envIT S) = some (256 * S.ab.cx) :=
  (t2 S).trans (F32.e2 h)
theorem e4 {S : Sh3} (h : PreT S.ab) : N.n4.eval (envIT S) = some S.ab.t :=
  (t4 S).trans (F32.e4 h)
theorem e6 {S : Sh3} (h : PreT S.ab) : N.n6.eval (envIT S) = some (if S.ab.T ≤ S.ab.t then 1 else 0) :=
  (t6 S).trans (F32.e6 h)
theorem e45 {S : Sh3} (h : PreW S.ab) : N.n45.eval (envIT S) = some (if S.ab.n < 4 * S.ab.r + 4 then 1 else 0) :=
  (t45 S).trans (F32.e45 h)
theorem e52 {S : Sh3} (h : PreW S.ab) : N.n52.eval (envIT S) = some (S.ab.A + 16 * S.ab.r) :=
  (t52 S).trans (F32.e52 h)
theorem e55 {S : Sh3} (h : PreW S.ab) : N.n55.eval (envIT S) = some 0 :=
  (t55 S).trans (F32.e55 h)
theorem e61 {S : Sh3} (h : PreW S.ab) : N.n61.eval (envIT S) = some (S.ab.B + 16 * S.ab.r) :=
  (t61 S).trans (F32.e61 h)
theorem e63 {S : Sh3} (h : PreW S.ab) : N.n63.eval (envIT S) = some 0 :=
  (t63 S).trans (F32.e63 h)
theorem e69 {S : Sh3} (h : PreW S.ac) : N.n69.eval (envIT S) = some (S.C + 16 * S.ab.r) :=
  (t69 S).trans (F32.e61 h)
theorem e71 {S : Sh3} (h : PreW S.ac) : N.n71.eval (envIT S) = some 0 :=
  (t71 S).trans (F32.e63 h)
theorem e72 {S : Sh3} (h : PreW S.ab) : N.n72.eval (envIT S) = some (S.ab.P + 16 * S.ab.r) :=
  (t72 S).trans (F32.e64 h)
theorem e75 {S : Sh3} (h : PreW S.ab) : N.n75.eval (envIT S) = some (S.ab.P + 16 * S.ab.r) :=
  (t75 S).trans (F32.e67 h)
theorem e76 {S : Sh3} (h : PreW S.ab) : N.n76.eval (envIT S) = some ((S.ab.P + 16 * S.ab.r) + 4) :=
  (t76 S).trans (F32.e68 h)
theorem e77 {S : Sh3} (h : PreW S.ab) : N.n77.eval (envIT S) = some ((S.ab.P + 16 * S.ab.r) + 8) :=
  (t77 S).trans (F32.e69 h)
theorem e78 {S : Sh3} (h : PreW S.ab) : N.n78.eval (envIT S) = some ((S.ab.P + 16 * S.ab.r) + 12) :=
  (t78 S).trans (F32.e70 h)
theorem e79 {S : Sh3} (h : PreW S.ab) : N.n79.eval (envIT S) = some ((S.ab.A + 16 * S.ab.r) + 8) :=
  (t79 S).trans (F32.e71 h)
theorem e80 {S : Sh3} (h : PreW S.ab) : N.n80.eval (envIT S) = some ((S.ab.B + 16 * S.ab.r) + 8) :=
  (t80 S).trans (F32.e72 h)
theorem e81 {S : Sh3} (h : PreW S.ac) : N.n81.eval (envIT S) = some ((S.C + 16 * S.ab.r) + 8) :=
  (t81 S).trans (F32.e72 h)
theorem e83 {S : Sh3} (h : PreW S.ab) : N.n83.eval (envIT S) = some (if S.ab.n ≤ 4 * S.ab.r then 1 else 0) :=
  (t83 S).trans (F32.e74 h)
theorem e88 {S : Sh3} (h : PreW S.ab) : N.n88.eval (envIT S) = some (if S.ab.n ≤ 4 * S.ab.r + 1 then 1 else 0) :=
  (t88 S).trans (F32.e79 h)
theorem e93 {S : Sh3} (h : PreW S.ab) : N.n93.eval (envIT S) = some (if S.ab.n ≤ 4 * S.ab.r + 2 then 1 else 0) :=
  (t93 S).trans (F32.e84 h)
theorem e99 {S : Sh3} (h : PreW S.ab) : N.n99.eval (envIT S) = some (if S.ab.n ≤ 4 * S.ab.r + 3 then 1 else 0) :=
  (t99 S).trans (F32.e90 h)
theorem e100 {S : Sh3} (h : PreW S.ab) : N.n100.eval (envIT S) = some ((S.ab.P + 16 * S.ab.r) + 4) :=
  (t100 S).trans (F32.e91 h)
theorem e101 {S : Sh3} (h : PreW S.ab) : N.n101.eval (envIT S) = some ((S.ab.A + 16 * S.ab.r) + 4) :=
  (t101 S).trans (F32.e92 h)
theorem e102 {S : Sh3} (h : PreW S.ab) : N.n102.eval (envIT S) = some ((S.ab.B + 16 * S.ab.r) + 4) :=
  (t102 S).trans (F32.e93 h)
theorem e103 {S : Sh3} (h : PreW S.ac) : N.n103.eval (envIT S) = some ((S.C + 16 * S.ab.r) + 4) :=
  (t103 S).trans (F32.e93 h)
theorem e104 {S : Sh3} (h : PreW S.ab) : N.n104.eval (envIT S) = some ((S.ab.P + 16 * S.ab.r) + 8) :=
  (t104 S).trans (F32.e94 h)
theorem e105 {S : Sh3} (h : PreW S.ab) : N.n105.eval (envIT S) = some ((S.ab.P + 16 * S.ab.r) + 12) :=
  (t105 S).trans (F32.e95 h)
theorem e106 {S : Sh3} (h : PreW S.ab) : N.n106.eval (envIT S) = some ((S.ab.A + 16 * S.ab.r) + 12) :=
  (t106 S).trans (F32.e96 h)
theorem e107 {S : Sh3} (h : PreW S.ab) : N.n107.eval (envIT S) = some ((S.ab.B + 16 * S.ab.r) + 12) :=
  (t107 S).trans (F32.e97 h)
theorem e108 {S : Sh3} (h : PreW S.ac) : N.n108.eval (envIT S) = some ((S.C + 16 * S.ab.r) + 12) :=
  (t108 S).trans (F32.e97 h)

end Sol.F32T
