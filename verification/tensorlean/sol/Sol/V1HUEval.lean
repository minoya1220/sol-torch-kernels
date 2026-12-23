import Sol.V1HUNodes
import Sol.V1HEval
import Sol.UnSymEval

/-! # Values of the vector-width-1 16-bit one-input kernel's integer terms

Each term is the 16-bit two-input width-1 kernel's (`V1HEval.lean`) with the parameters at the one-input
offsets. Under `envIU s` (`UnSymEval.lean`) it evaluates exactly as the two-input term does under
`envI s` (`rfl`), so every `V1H` lemma carries over. Shapes are `AddSym.Sh` with the input also in the
second input's fields (`b := a`, `sb := sa`). -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.V1HU
open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P Sh.A PreT envI qW)
open Sol.UnSym (envIU)
open IntEval

theorem t0 (s : Sh) : N.n0.eval (envIU s) = V1H.N.n0.eval (envI s) := rfl
theorem t1 (s : Sh) : N.n1.eval (envIU s) = V1H.N.n1.eval (envI s) := rfl
theorem t2 (s : Sh) : N.n2.eval (envIU s) = V1H.N.n2.eval (envI s) := rfl
theorem t3 (s : Sh) : N.n3.eval (envIU s) = V1H.N.n3.eval (envI s) := rfl
theorem t4 (s : Sh) : N.n4.eval (envIU s) = V1H.N.n4.eval (envI s) := rfl
theorem t5 (s : Sh) : N.n5.eval (envIU s) = V1H.N.n5.eval (envI s) := rfl
theorem t6 (s : Sh) : N.n6.eval (envIU s) = V1H.N.n6.eval (envI s) := rfl
theorem t7 (s : Sh) : N.n7.eval (envIU s) = V1H.N.n7.eval (envI s) := rfl
theorem t8 (s : Sh) : N.n8.eval (envIU s) = V1H.N.n8.eval (envI s) := rfl
theorem t9 (s : Sh) : N.n9.eval (envIU s) = V1H.N.n9.eval (envI s) := rfl
theorem t10 (s : Sh) : N.n10.eval (envIU s) = V1H.N.n10.eval (envI s) := rfl
theorem t11 (s : Sh) : N.n11.eval (envIU s) = V1H.N.n11.eval (envI s) := rfl
theorem t12 (s : Sh) : N.n12.eval (envIU s) = V1H.N.n12.eval (envI s) := rfl
theorem t13 (s : Sh) : N.n13.eval (envIU s) = V1H.N.n13.eval (envI s) := rfl
theorem t14 (s : Sh) : N.n14.eval (envIU s) = V1H.N.n14.eval (envI s) := rfl
theorem t15 (s : Sh) : N.n15.eval (envIU s) = V1H.N.n15.eval (envI s) := rfl
theorem t16 (s : Sh) : N.n16.eval (envIU s) = V1H.N.n16.eval (envI s) := rfl
theorem t17 (s : Sh) : N.n17.eval (envIU s) = V1H.N.n17.eval (envI s) := rfl
theorem t18 (s : Sh) : N.n18.eval (envIU s) = V1H.N.n18.eval (envI s) := rfl
theorem t19 (s : Sh) : N.n19.eval (envIU s) = V1H.N.n19.eval (envI s) := rfl
theorem t20 (s : Sh) : N.n20.eval (envIU s) = V1H.N.n20.eval (envI s) := rfl
theorem t21 (s : Sh) : N.n21.eval (envIU s) = V1H.N.n21.eval (envI s) := rfl
theorem t22 (s : Sh) : N.n22.eval (envIU s) = V1H.N.n22.eval (envI s) := rfl
theorem t23 (s : Sh) : N.n23.eval (envIU s) = V1H.N.n23.eval (envI s) := rfl
theorem t24 (s : Sh) : N.n24.eval (envIU s) = V1H.N.n24.eval (envI s) := rfl
theorem t25 (s : Sh) : N.n25.eval (envIU s) = V1H.N.n25.eval (envI s) := rfl
theorem t26 (s : Sh) : N.n26.eval (envIU s) = V1H.N.n26.eval (envI s) := rfl
theorem t27 (s : Sh) : N.n27.eval (envIU s) = V1H.N.n27.eval (envI s) := rfl
theorem t28 (s : Sh) : N.n28.eval (envIU s) = V1H.N.n28.eval (envI s) := rfl
theorem t29 (s : Sh) : N.n29.eval (envIU s) = V1H.N.n29.eval (envI s) := rfl
theorem t30 (s : Sh) : N.n30.eval (envIU s) = V1H.N.n30.eval (envI s) := rfl
theorem t31 (s : Sh) : N.n31.eval (envIU s) = V1H.N.n31.eval (envI s) := rfl
theorem t32 (s : Sh) : N.n32.eval (envIU s) = V1H.N.n32.eval (envI s) := rfl
theorem t33 (s : Sh) : N.n33.eval (envIU s) = V1H.N.n33.eval (envI s) := rfl
theorem t34 (s : Sh) : N.n34.eval (envIU s) = V1H.N.n34.eval (envI s) := rfl
theorem t35 (s : Sh) : N.n35.eval (envIU s) = V1H.N.n35.eval (envI s) := rfl
theorem t36 (s : Sh) : N.n36.eval (envIU s) = V1H.N.n36.eval (envI s) := rfl
theorem t37 (s : Sh) : N.n37.eval (envIU s) = V1H.N.n37.eval (envI s) := rfl
theorem t38 (s : Sh) : N.n38.eval (envIU s) = V1H.N.n38.eval (envI s) := rfl
theorem t39 (s : Sh) : N.n39.eval (envIU s) = V1H.N.n39.eval (envI s) := rfl
theorem t40 (s : Sh) : N.n40.eval (envIU s) = V1H.N.n40.eval (envI s) := rfl
theorem t41 (s : Sh) : N.n41.eval (envIU s) = V1H.N.n41.eval (envI s) := rfl

theorem e6 {s : Sh} (h : PreT s) : N.n6.eval (envIU s) = some (if s.T ≤ s.t then 1 else 0) :=
  (t6 s).trans (V1H.e6 h)
theorem e19 {s : Sh} (h : PreT s) (hn0 : 0 ≤ s.n) (hn1 : s.n < 2 ^ 31) :
    N.n19.eval (envIU s) = some (if s.n ≤ s.r then 1 else 0) := (t19 s).trans (V1H.e19 h hn0 hn1)
theorem e34 {s : Sh} (h : V1H.PreW s) : N.n34.eval (envIU s) = some (s.P + 2 * s.r) := (t34 s).trans (V1H.e34 h)
theorem e41 {s : Sh} (h : V1H.PreW s) : N.n41.eval (envIU s) = some (s.A + 2 * s.r) := (t41 s).trans (V1H.e41 h)

end Sol.V1HU
