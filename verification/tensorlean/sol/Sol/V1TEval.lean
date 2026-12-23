import Sol.V1TNodes
import Sol.V1Eval
import Sol.F32TEval

/-! # Values of the vector-width-1 fp32 three-input kernel's integer terms

Terms `n0` to `n49` are the two-input width-1 kernel's (`V1Eval.lean`) at the three-input parameter
offsets; under `envIT S` (`F32TEval.lean`) each evaluates exactly as the two-input term under
`envI S.ab` (`rfl`). `n50` to `n56` address the third input the way `n43` to `n49` address the second,
so they evaluate as those terms under `envI S.ac`. Every `V1` lemma carries over. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.V1T
open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B PreT envI qW)
open Sol.F32T (Sh3 Sh3.ab Sh3.ac Sh3.C envIT)

theorem t0 (S : Sh3) : N.n0.eval (envIT S) = V1.N.n0.eval (envI S.ab) := rfl
theorem t1 (S : Sh3) : N.n1.eval (envIT S) = V1.N.n1.eval (envI S.ab) := rfl
theorem t2 (S : Sh3) : N.n2.eval (envIT S) = V1.N.n2.eval (envI S.ab) := rfl
theorem t3 (S : Sh3) : N.n3.eval (envIT S) = V1.N.n3.eval (envI S.ab) := rfl
theorem t4 (S : Sh3) : N.n4.eval (envIT S) = V1.N.n4.eval (envI S.ab) := rfl
theorem t5 (S : Sh3) : N.n5.eval (envIT S) = V1.N.n5.eval (envI S.ab) := rfl
theorem t6 (S : Sh3) : N.n6.eval (envIT S) = V1.N.n6.eval (envI S.ab) := rfl
theorem t7 (S : Sh3) : N.n7.eval (envIT S) = V1.N.n7.eval (envI S.ab) := rfl
theorem t8 (S : Sh3) : N.n8.eval (envIT S) = V1.N.n8.eval (envI S.ab) := rfl
theorem t9 (S : Sh3) : N.n9.eval (envIT S) = V1.N.n9.eval (envI S.ab) := rfl
theorem t10 (S : Sh3) : N.n10.eval (envIT S) = V1.N.n10.eval (envI S.ab) := rfl
theorem t11 (S : Sh3) : N.n11.eval (envIT S) = V1.N.n11.eval (envI S.ab) := rfl
theorem t12 (S : Sh3) : N.n12.eval (envIT S) = V1.N.n12.eval (envI S.ab) := rfl
theorem t13 (S : Sh3) : N.n13.eval (envIT S) = V1.N.n13.eval (envI S.ab) := rfl
theorem t14 (S : Sh3) : N.n14.eval (envIT S) = V1.N.n14.eval (envI S.ab) := rfl
theorem t15 (S : Sh3) : N.n15.eval (envIT S) = V1.N.n15.eval (envI S.ab) := rfl
theorem t16 (S : Sh3) : N.n16.eval (envIT S) = V1.N.n16.eval (envI S.ab) := rfl
theorem t17 (S : Sh3) : N.n17.eval (envIT S) = V1.N.n17.eval (envI S.ab) := rfl
theorem t18 (S : Sh3) : N.n18.eval (envIT S) = V1.N.n18.eval (envI S.ab) := rfl
theorem t19 (S : Sh3) : N.n19.eval (envIT S) = V1.N.n19.eval (envI S.ab) := rfl
theorem t20 (S : Sh3) : N.n20.eval (envIT S) = V1.N.n20.eval (envI S.ab) := rfl
theorem t21 (S : Sh3) : N.n21.eval (envIT S) = V1.N.n21.eval (envI S.ab) := rfl
theorem t22 (S : Sh3) : N.n22.eval (envIT S) = V1.N.n22.eval (envI S.ab) := rfl
theorem t23 (S : Sh3) : N.n23.eval (envIT S) = V1.N.n23.eval (envI S.ab) := rfl
theorem t24 (S : Sh3) : N.n24.eval (envIT S) = V1.N.n24.eval (envI S.ab) := rfl
theorem t25 (S : Sh3) : N.n25.eval (envIT S) = V1.N.n25.eval (envI S.ab) := rfl
theorem t26 (S : Sh3) : N.n26.eval (envIT S) = V1.N.n26.eval (envI S.ab) := rfl
theorem t27 (S : Sh3) : N.n27.eval (envIT S) = V1.N.n27.eval (envI S.ab) := rfl
theorem t28 (S : Sh3) : N.n28.eval (envIT S) = V1.N.n28.eval (envI S.ab) := rfl
theorem t29 (S : Sh3) : N.n29.eval (envIT S) = V1.N.n29.eval (envI S.ab) := rfl
theorem t30 (S : Sh3) : N.n30.eval (envIT S) = V1.N.n30.eval (envI S.ab) := rfl
theorem t31 (S : Sh3) : N.n31.eval (envIT S) = V1.N.n31.eval (envI S.ab) := rfl
theorem t32 (S : Sh3) : N.n32.eval (envIT S) = V1.N.n32.eval (envI S.ab) := rfl
theorem t33 (S : Sh3) : N.n33.eval (envIT S) = V1.N.n33.eval (envI S.ab) := rfl
theorem t34 (S : Sh3) : N.n34.eval (envIT S) = V1.N.n34.eval (envI S.ab) := rfl
theorem t35 (S : Sh3) : N.n35.eval (envIT S) = V1.N.n35.eval (envI S.ab) := rfl
theorem t36 (S : Sh3) : N.n36.eval (envIT S) = V1.N.n36.eval (envI S.ab) := rfl
theorem t37 (S : Sh3) : N.n37.eval (envIT S) = V1.N.n37.eval (envI S.ab) := rfl
theorem t38 (S : Sh3) : N.n38.eval (envIT S) = V1.N.n38.eval (envI S.ab) := rfl
theorem t39 (S : Sh3) : N.n39.eval (envIT S) = V1.N.n39.eval (envI S.ab) := rfl
theorem t40 (S : Sh3) : N.n40.eval (envIT S) = V1.N.n40.eval (envI S.ab) := rfl
theorem t41 (S : Sh3) : N.n41.eval (envIT S) = V1.N.n41.eval (envI S.ab) := rfl
theorem t42 (S : Sh3) : N.n42.eval (envIT S) = V1.N.n42.eval (envI S.ab) := rfl
theorem t43 (S : Sh3) : N.n43.eval (envIT S) = V1.N.n43.eval (envI S.ab) := rfl
theorem t44 (S : Sh3) : N.n44.eval (envIT S) = V1.N.n44.eval (envI S.ab) := rfl
theorem t45 (S : Sh3) : N.n45.eval (envIT S) = V1.N.n45.eval (envI S.ab) := rfl
theorem t46 (S : Sh3) : N.n46.eval (envIT S) = V1.N.n46.eval (envI S.ab) := rfl
theorem t47 (S : Sh3) : N.n47.eval (envIT S) = V1.N.n47.eval (envI S.ab) := rfl
theorem t48 (S : Sh3) : N.n48.eval (envIT S) = V1.N.n48.eval (envI S.ab) := rfl
theorem t49 (S : Sh3) : N.n49.eval (envIT S) = V1.N.n49.eval (envI S.ab) := rfl
theorem t50 (S : Sh3) : N.n50.eval (envIT S) = V1.N.n43.eval (envI S.ac) := rfl
theorem t51 (S : Sh3) : N.n51.eval (envIT S) = V1.N.n44.eval (envI S.ac) := rfl
theorem t52 (S : Sh3) : N.n52.eval (envIT S) = V1.N.n45.eval (envI S.ac) := rfl
theorem t53 (S : Sh3) : N.n53.eval (envIT S) = V1.N.n46.eval (envI S.ac) := rfl
theorem t54 (S : Sh3) : N.n54.eval (envIT S) = V1.N.n47.eval (envI S.ac) := rfl
theorem t55 (S : Sh3) : N.n55.eval (envIT S) = V1.N.n48.eval (envI S.ac) := rfl
theorem t56 (S : Sh3) : N.n56.eval (envIT S) = V1.N.n49.eval (envI S.ac) := rfl

theorem e6 {S : Sh3} (h : PreT S.ab) : N.n6.eval (envIT S) = some (if S.ab.T ≤ S.ab.t then 1 else 0) :=
  (t6 S).trans (V1.e6 h)
theorem e19 {S : Sh3} (h : PreT S.ab) (hn0 : 0 ≤ S.ab.n) (hn1 : S.ab.n < 2 ^ 31) :
    N.n19.eval (envIT S) = some (if S.ab.n ≤ S.ab.r then 1 else 0) := (t19 S).trans (V1.e19 h hn0 hn1)
theorem e35 {S : Sh3} (h : V1.PreW S.ab) : N.n35.eval (envIT S) = some (S.ab.P + 4 * S.ab.r) :=
  (t35 S).trans (V1.e35 h)
theorem e42 {S : Sh3} (h : V1.PreW S.ab) : N.n42.eval (envIT S) = some (S.ab.A + 4 * S.ab.r) :=
  (t42 S).trans (V1.e42 h)
theorem e49 {S : Sh3} (h : V1.PreW S.ab) : N.n49.eval (envIT S) = some (S.ab.B + 4 * S.ab.r) :=
  (t49 S).trans (V1.e49 h)
theorem e56 {S : Sh3} (h : V1.PreW S.ac) : N.n56.eval (envIT S) = some (S.C + 4 * S.ab.r) :=
  (t56 S).trans (V1.e49 h)

end Sol.V1T
