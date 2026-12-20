import Sol.V1UNodes
import Sol.V1Eval
import Sol.F32UEval

/-! # Values of the vector-width-1 fp32 one-input kernel's integer terms

Each term is the two-input width-1 kernel's (`V1Eval.lean`) with the parameters at the one-input
offsets. Under `envIU s` (`F32UEval.lean`) it evaluates exactly as the two-input term does under
`envI s` (`rfl`), so every `V1` lemma carries over. Shapes are `F32.Sh` with the input also in the
second input's fields (`b := a`, `sb := sa`). -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.V1U
open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A PreT envI qW)
open Sol.F32U (envIU)
open IntEval

theorem t0 (s : Sh) : N.n0.eval (envIU s) = V1.N.n0.eval (envI s) := rfl
theorem t1 (s : Sh) : N.n1.eval (envIU s) = V1.N.n1.eval (envI s) := rfl
theorem t2 (s : Sh) : N.n2.eval (envIU s) = V1.N.n2.eval (envI s) := rfl
theorem t3 (s : Sh) : N.n3.eval (envIU s) = V1.N.n3.eval (envI s) := rfl
theorem t4 (s : Sh) : N.n4.eval (envIU s) = V1.N.n4.eval (envI s) := rfl
theorem t5 (s : Sh) : N.n5.eval (envIU s) = V1.N.n5.eval (envI s) := rfl
theorem t6 (s : Sh) : N.n6.eval (envIU s) = V1.N.n6.eval (envI s) := rfl
theorem t7 (s : Sh) : N.n7.eval (envIU s) = V1.N.n7.eval (envI s) := rfl
theorem t8 (s : Sh) : N.n8.eval (envIU s) = V1.N.n8.eval (envI s) := rfl
theorem t9 (s : Sh) : N.n9.eval (envIU s) = V1.N.n9.eval (envI s) := rfl
theorem t10 (s : Sh) : N.n10.eval (envIU s) = V1.N.n10.eval (envI s) := rfl
theorem t11 (s : Sh) : N.n11.eval (envIU s) = V1.N.n11.eval (envI s) := rfl
theorem t12 (s : Sh) : N.n12.eval (envIU s) = V1.N.n12.eval (envI s) := rfl
theorem t13 (s : Sh) : N.n13.eval (envIU s) = V1.N.n13.eval (envI s) := rfl
theorem t14 (s : Sh) : N.n14.eval (envIU s) = V1.N.n14.eval (envI s) := rfl
theorem t15 (s : Sh) : N.n15.eval (envIU s) = V1.N.n15.eval (envI s) := rfl
theorem t16 (s : Sh) : N.n16.eval (envIU s) = V1.N.n16.eval (envI s) := rfl
theorem t17 (s : Sh) : N.n17.eval (envIU s) = V1.N.n17.eval (envI s) := rfl
theorem t18 (s : Sh) : N.n18.eval (envIU s) = V1.N.n18.eval (envI s) := rfl
theorem t19 (s : Sh) : N.n19.eval (envIU s) = V1.N.n19.eval (envI s) := rfl
theorem t20 (s : Sh) : N.n20.eval (envIU s) = V1.N.n20.eval (envI s) := rfl
theorem t21 (s : Sh) : N.n21.eval (envIU s) = V1.N.n21.eval (envI s) := rfl
theorem t22 (s : Sh) : N.n22.eval (envIU s) = V1.N.n22.eval (envI s) := rfl
theorem t23 (s : Sh) : N.n23.eval (envIU s) = V1.N.n23.eval (envI s) := rfl
theorem t24 (s : Sh) : N.n24.eval (envIU s) = V1.N.n24.eval (envI s) := rfl
theorem t25 (s : Sh) : N.n25.eval (envIU s) = V1.N.n25.eval (envI s) := rfl
theorem t26 (s : Sh) : N.n26.eval (envIU s) = V1.N.n26.eval (envI s) := rfl
theorem t27 (s : Sh) : N.n27.eval (envIU s) = V1.N.n27.eval (envI s) := rfl
theorem t28 (s : Sh) : N.n28.eval (envIU s) = V1.N.n28.eval (envI s) := rfl
theorem t29 (s : Sh) : N.n29.eval (envIU s) = V1.N.n29.eval (envI s) := rfl
theorem t30 (s : Sh) : N.n30.eval (envIU s) = V1.N.n30.eval (envI s) := rfl
theorem t31 (s : Sh) : N.n31.eval (envIU s) = V1.N.n31.eval (envI s) := rfl
theorem t32 (s : Sh) : N.n32.eval (envIU s) = V1.N.n32.eval (envI s) := rfl
theorem t33 (s : Sh) : N.n33.eval (envIU s) = V1.N.n33.eval (envI s) := rfl
theorem t34 (s : Sh) : N.n34.eval (envIU s) = V1.N.n34.eval (envI s) := rfl
theorem t35 (s : Sh) : N.n35.eval (envIU s) = V1.N.n35.eval (envI s) := rfl
theorem t36 (s : Sh) : N.n36.eval (envIU s) = V1.N.n36.eval (envI s) := rfl
theorem t37 (s : Sh) : N.n37.eval (envIU s) = V1.N.n37.eval (envI s) := rfl
theorem t38 (s : Sh) : N.n38.eval (envIU s) = V1.N.n38.eval (envI s) := rfl
theorem t39 (s : Sh) : N.n39.eval (envIU s) = V1.N.n39.eval (envI s) := rfl
theorem t40 (s : Sh) : N.n40.eval (envIU s) = V1.N.n40.eval (envI s) := rfl
theorem t41 (s : Sh) : N.n41.eval (envIU s) = V1.N.n41.eval (envI s) := rfl
theorem t42 (s : Sh) : N.n42.eval (envIU s) = V1.N.n42.eval (envI s) := rfl

theorem e6 {s : Sh} (h : PreT s) : N.n6.eval (envIU s) = some (if s.T ≤ s.t then 1 else 0) :=
  (t6 s).trans (V1.e6 h)
theorem e19 {s : Sh} (h : PreT s) (hn0 : 0 ≤ s.n) (hn1 : s.n < 2 ^ 31) :
    N.n19.eval (envIU s) = some (if s.n ≤ s.r then 1 else 0) := (t19 s).trans (V1.e19 h hn0 hn1)
theorem e35 {s : Sh} (h : V1.PreW s) : N.n35.eval (envIU s) = some (s.P + 4 * s.r) := (t35 s).trans (V1.e35 h)
theorem e42 {s : Sh} (h : V1.PreW s) : N.n42.eval (envIU s) = some (s.A + 4 * s.r) := (t42 s).trans (V1.e42 h)

end Sol.V1U
