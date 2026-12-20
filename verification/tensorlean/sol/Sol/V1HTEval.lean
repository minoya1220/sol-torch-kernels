import Sol.V1HTNodes
import Sol.V1HEval
import Sol.F32TEval

/-! # Values of the vector-width-1 16-bit three-input kernel's integer terms

The three-input shape `Sh3` and valuation `envIT` are the fp32 three-input kernel's (`F32TEval.lean`):
the 16-bit kernel has the same parameter layout. `S.abH` and `S.acH` are its two-input 16-bit views.
Terms `n0` to `n48` are the 16-bit two-input width-1 kernel's (`V1HEval.lean`) at the three-input
offsets, and evaluate as those terms under `envI S.abH` (`rfl`); `n49` to `n55` address the third input
as `n42` to `n48` address the second, so they evaluate as those under `envI S.acH`. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.V1HT
open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B PreT envI qW)
open Sol.F32T (Sh3 envIT)

/-- The 16-bit two-input shape with inputs `a` and `b`. -/
def _root_.Sol.F32T.Sh3.abH (S : Sh3) : Sh := ⟨S.cx, S.tid, S.a, S.b, S.o, S.n, S.W, S.T, S.sa, S.sb, S.so⟩
/-- The 16-bit two-input shape with inputs `a` and `c`. -/
def _root_.Sol.F32T.Sh3.acH (S : Sh3) : Sh := ⟨S.cx, S.tid, S.a, S.c, S.o, S.n, S.W, S.T, S.sa, S.sc, S.so⟩
/-- The start of the third input's row, 16-bit elements. -/
def _root_.Sol.F32T.Sh3.CH (S : Sh3) : ℤ := S.acH.B

theorem t0 (S : Sh3) : N.n0.eval (envIT S) = V1H.N.n0.eval (envI S.abH) := rfl
theorem t1 (S : Sh3) : N.n1.eval (envIT S) = V1H.N.n1.eval (envI S.abH) := rfl
theorem t2 (S : Sh3) : N.n2.eval (envIT S) = V1H.N.n2.eval (envI S.abH) := rfl
theorem t3 (S : Sh3) : N.n3.eval (envIT S) = V1H.N.n3.eval (envI S.abH) := rfl
theorem t4 (S : Sh3) : N.n4.eval (envIT S) = V1H.N.n4.eval (envI S.abH) := rfl
theorem t5 (S : Sh3) : N.n5.eval (envIT S) = V1H.N.n5.eval (envI S.abH) := rfl
theorem t6 (S : Sh3) : N.n6.eval (envIT S) = V1H.N.n6.eval (envI S.abH) := rfl
theorem t7 (S : Sh3) : N.n7.eval (envIT S) = V1H.N.n7.eval (envI S.abH) := rfl
theorem t8 (S : Sh3) : N.n8.eval (envIT S) = V1H.N.n8.eval (envI S.abH) := rfl
theorem t9 (S : Sh3) : N.n9.eval (envIT S) = V1H.N.n9.eval (envI S.abH) := rfl
theorem t10 (S : Sh3) : N.n10.eval (envIT S) = V1H.N.n10.eval (envI S.abH) := rfl
theorem t11 (S : Sh3) : N.n11.eval (envIT S) = V1H.N.n11.eval (envI S.abH) := rfl
theorem t12 (S : Sh3) : N.n12.eval (envIT S) = V1H.N.n12.eval (envI S.abH) := rfl
theorem t13 (S : Sh3) : N.n13.eval (envIT S) = V1H.N.n13.eval (envI S.abH) := rfl
theorem t14 (S : Sh3) : N.n14.eval (envIT S) = V1H.N.n14.eval (envI S.abH) := rfl
theorem t15 (S : Sh3) : N.n15.eval (envIT S) = V1H.N.n15.eval (envI S.abH) := rfl
theorem t16 (S : Sh3) : N.n16.eval (envIT S) = V1H.N.n16.eval (envI S.abH) := rfl
theorem t17 (S : Sh3) : N.n17.eval (envIT S) = V1H.N.n17.eval (envI S.abH) := rfl
theorem t18 (S : Sh3) : N.n18.eval (envIT S) = V1H.N.n18.eval (envI S.abH) := rfl
theorem t19 (S : Sh3) : N.n19.eval (envIT S) = V1H.N.n19.eval (envI S.abH) := rfl
theorem t20 (S : Sh3) : N.n20.eval (envIT S) = V1H.N.n20.eval (envI S.abH) := rfl
theorem t21 (S : Sh3) : N.n21.eval (envIT S) = V1H.N.n21.eval (envI S.abH) := rfl
theorem t22 (S : Sh3) : N.n22.eval (envIT S) = V1H.N.n22.eval (envI S.abH) := rfl
theorem t23 (S : Sh3) : N.n23.eval (envIT S) = V1H.N.n23.eval (envI S.abH) := rfl
theorem t24 (S : Sh3) : N.n24.eval (envIT S) = V1H.N.n24.eval (envI S.abH) := rfl
theorem t25 (S : Sh3) : N.n25.eval (envIT S) = V1H.N.n25.eval (envI S.abH) := rfl
theorem t26 (S : Sh3) : N.n26.eval (envIT S) = V1H.N.n26.eval (envI S.abH) := rfl
theorem t27 (S : Sh3) : N.n27.eval (envIT S) = V1H.N.n27.eval (envI S.abH) := rfl
theorem t28 (S : Sh3) : N.n28.eval (envIT S) = V1H.N.n28.eval (envI S.abH) := rfl
theorem t29 (S : Sh3) : N.n29.eval (envIT S) = V1H.N.n29.eval (envI S.abH) := rfl
theorem t30 (S : Sh3) : N.n30.eval (envIT S) = V1H.N.n30.eval (envI S.abH) := rfl
theorem t31 (S : Sh3) : N.n31.eval (envIT S) = V1H.N.n31.eval (envI S.abH) := rfl
theorem t32 (S : Sh3) : N.n32.eval (envIT S) = V1H.N.n32.eval (envI S.abH) := rfl
theorem t33 (S : Sh3) : N.n33.eval (envIT S) = V1H.N.n33.eval (envI S.abH) := rfl
theorem t34 (S : Sh3) : N.n34.eval (envIT S) = V1H.N.n34.eval (envI S.abH) := rfl
theorem t35 (S : Sh3) : N.n35.eval (envIT S) = V1H.N.n35.eval (envI S.abH) := rfl
theorem t36 (S : Sh3) : N.n36.eval (envIT S) = V1H.N.n36.eval (envI S.abH) := rfl
theorem t37 (S : Sh3) : N.n37.eval (envIT S) = V1H.N.n37.eval (envI S.abH) := rfl
theorem t38 (S : Sh3) : N.n38.eval (envIT S) = V1H.N.n38.eval (envI S.abH) := rfl
theorem t39 (S : Sh3) : N.n39.eval (envIT S) = V1H.N.n39.eval (envI S.abH) := rfl
theorem t40 (S : Sh3) : N.n40.eval (envIT S) = V1H.N.n40.eval (envI S.abH) := rfl
theorem t41 (S : Sh3) : N.n41.eval (envIT S) = V1H.N.n41.eval (envI S.abH) := rfl
theorem t42 (S : Sh3) : N.n42.eval (envIT S) = V1H.N.n42.eval (envI S.abH) := rfl
theorem t43 (S : Sh3) : N.n43.eval (envIT S) = V1H.N.n43.eval (envI S.abH) := rfl
theorem t44 (S : Sh3) : N.n44.eval (envIT S) = V1H.N.n44.eval (envI S.abH) := rfl
theorem t45 (S : Sh3) : N.n45.eval (envIT S) = V1H.N.n45.eval (envI S.abH) := rfl
theorem t46 (S : Sh3) : N.n46.eval (envIT S) = V1H.N.n46.eval (envI S.abH) := rfl
theorem t47 (S : Sh3) : N.n47.eval (envIT S) = V1H.N.n47.eval (envI S.abH) := rfl
theorem t48 (S : Sh3) : N.n48.eval (envIT S) = V1H.N.n48.eval (envI S.abH) := rfl
theorem t49 (S : Sh3) : N.n49.eval (envIT S) = V1H.N.n42.eval (envI S.acH) := rfl
theorem t50 (S : Sh3) : N.n50.eval (envIT S) = V1H.N.n43.eval (envI S.acH) := rfl
theorem t51 (S : Sh3) : N.n51.eval (envIT S) = V1H.N.n44.eval (envI S.acH) := rfl
theorem t52 (S : Sh3) : N.n52.eval (envIT S) = V1H.N.n45.eval (envI S.acH) := rfl
theorem t53 (S : Sh3) : N.n53.eval (envIT S) = V1H.N.n46.eval (envI S.acH) := rfl
theorem t54 (S : Sh3) : N.n54.eval (envIT S) = V1H.N.n47.eval (envI S.acH) := rfl
theorem t55 (S : Sh3) : N.n55.eval (envIT S) = V1H.N.n48.eval (envI S.acH) := rfl

theorem e6 {S : Sh3} (h : PreT S.abH) : N.n6.eval (envIT S) = some (if S.abH.T ≤ S.abH.t then 1 else 0) :=
  (t6 S).trans (V1H.e6 h)
theorem e19 {S : Sh3} (h : PreT S.abH) (hn0 : 0 ≤ S.abH.n) (hn1 : S.abH.n < 2 ^ 31) :
    N.n19.eval (envIT S) = some (if S.abH.n ≤ S.abH.r then 1 else 0) := (t19 S).trans (V1H.e19 h hn0 hn1)
theorem e34 {S : Sh3} (h : V1H.PreW S.abH) : N.n34.eval (envIT S) = some (S.abH.P + 2 * S.abH.r) :=
  (t34 S).trans (V1H.e34 h)
theorem e41 {S : Sh3} (h : V1H.PreW S.abH) : N.n41.eval (envIT S) = some (S.abH.A + 2 * S.abH.r) :=
  (t41 S).trans (V1H.e41 h)
theorem e48 {S : Sh3} (h : V1H.PreW S.abH) : N.n48.eval (envIT S) = some (S.abH.B + 2 * S.abH.r) :=
  (t48 S).trans (V1H.e48 h)
theorem e55 {S : Sh3} (h : V1H.PreW S.acH) : N.n55.eval (envIT S) = some (S.CH + 2 * S.abH.r) :=
  (t55 S).trans (V1H.e48 h)

end Sol.V1HT
