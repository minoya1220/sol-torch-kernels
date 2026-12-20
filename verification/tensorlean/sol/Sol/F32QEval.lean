import Sol.F32QNodes
import Sol.F32OEval

/-! # Address facts for the fp32 one-input kernel with two outer dimensions

The one-input kernel computes its addresses with the same instructions as the two-input kernel with two
outer dimensions (`F32OEval.lean`), on its own parameter offsets. Each of its address and guard terms,
valued at its offsets (`envIQ`), evaluates exactly like the two-input kernel's term for the same
quantity under `envIO` (`rfl`), so the two-input kernel's lemmas, row starts included, carry over. The
second input's fields of the shape are unused here. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.F32Q
open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B PreT PreW)
open Sol.F32O (Ext envIO off OkO PreWO)

/-- The kernel's integer valuation: parameters at its own offsets. -/
def envIQ (s : Sh) (x : Ext) : Var → Option ℤ
  | .tid => some s.tid
  | .sreg .ctaidX => some s.cx
  | .param 0 .w64 => some x.a0
  | .param 8 .w64 => some s.o
  | .param 16 .w32 => some s.n
  | .param 20 .w32 => some s.W
  | .param 24 .w32 => some s.T
  | .param 28 .w32 => some x.S0
  | .param 36 .w32 => some x.sa0
  | .param 40 .w32 => some x.sa1
  | .param 44 .w32 => some s.so
  | .param 48 .w32 => some x.so1
  | _ => none

theorem t6 (s : Sh) (x : Ext) : N.n6.eval (envIQ s x) = F32O.N.n6.eval (envIO s x) := rfl
theorem t53 (s : Sh) (x : Ext) : N.n53.eval (envIQ s x) = F32O.N.n53.eval (envIO s x) := rfl
theorem t62 (s : Sh) (x : Ext) : N.n62.eval (envIQ s x) = F32O.N.n62.eval (envIO s x) := rfl
theorem t65 (s : Sh) (x : Ext) : N.n65.eval (envIQ s x) = F32O.N.n65.eval (envIO s x) := rfl
theorem t66 (s : Sh) (x : Ext) : N.n66.eval (envIQ s x) = F32O.N.n76.eval (envIO s x) := rfl
theorem t69 (s : Sh) (x : Ext) : N.n69.eval (envIQ s x) = F32O.N.n79.eval (envIO s x) := rfl
theorem t70 (s : Sh) (x : Ext) : N.n70.eval (envIQ s x) = F32O.N.n80.eval (envIO s x) := rfl
theorem t71 (s : Sh) (x : Ext) : N.n71.eval (envIQ s x) = F32O.N.n81.eval (envIO s x) := rfl
theorem t72 (s : Sh) (x : Ext) : N.n72.eval (envIQ s x) = F32O.N.n82.eval (envIO s x) := rfl
theorem t73 (s : Sh) (x : Ext) : N.n73.eval (envIQ s x) = F32O.N.n83.eval (envIO s x) := rfl
theorem t75 (s : Sh) (x : Ext) : N.n75.eval (envIQ s x) = F32O.N.n86.eval (envIO s x) := rfl
theorem t80 (s : Sh) (x : Ext) : N.n80.eval (envIQ s x) = F32O.N.n91.eval (envIO s x) := rfl
theorem t85 (s : Sh) (x : Ext) : N.n85.eval (envIQ s x) = F32O.N.n96.eval (envIO s x) := rfl
theorem t91 (s : Sh) (x : Ext) : N.n91.eval (envIQ s x) = F32O.N.n102.eval (envIO s x) := rfl
theorem t92 (s : Sh) (x : Ext) : N.n92.eval (envIQ s x) = F32O.N.n103.eval (envIO s x) := rfl
theorem t93 (s : Sh) (x : Ext) : N.n93.eval (envIQ s x) = F32O.N.n104.eval (envIO s x) := rfl
theorem t94 (s : Sh) (x : Ext) : N.n94.eval (envIQ s x) = F32O.N.n106.eval (envIO s x) := rfl
theorem t95 (s : Sh) (x : Ext) : N.n95.eval (envIQ s x) = F32O.N.n107.eval (envIO s x) := rfl
theorem t96 (s : Sh) (x : Ext) : N.n96.eval (envIQ s x) = F32O.N.n108.eval (envIO s x) := rfl

theorem e6 {s : Sh} {x : Ext} (h : PreT s) : N.n6.eval (envIQ s x) = some (if s.T ≤ s.t then 1 else 0) :=
  (t6 s x).trans (F32O.e6 h)
theorem e53 {s : Sh} {x : Ext} (h : PreWO s x) : N.n53.eval (envIQ s x) = some (if s.n < 4 * s.r + 4 then 1 else 0) :=
  (t53 s x).trans (F32O.e53 h)
theorem e62 {s : Sh} {x : Ext} (h : PreWO s x) : N.n62.eval (envIQ s x) = some (s.A + 16 * s.r) :=
  (t62 s x).trans (F32O.e62 h)
theorem e65 {s : Sh} {x : Ext} (h : PreWO s x) : N.n65.eval (envIQ s x) = some 0 :=
  (t65 s x).trans (F32O.e65 h)
theorem e66 {s : Sh} {x : Ext} (h : PreWO s x) : N.n66.eval (envIQ s x) = some (s.P + 16 * s.r) :=
  (t66 s x).trans (F32O.e76 h)
theorem e69 {s : Sh} {x : Ext} (h : PreWO s x) : N.n69.eval (envIQ s x) = some (s.P + 16 * s.r) :=
  (t69 s x).trans (F32O.e79 h)
theorem e70 {s : Sh} {x : Ext} (h : PreWO s x) : N.n70.eval (envIQ s x) = some ((s.P + 16 * s.r) + 4) :=
  (t70 s x).trans (F32O.e80 h)
theorem e71 {s : Sh} {x : Ext} (h : PreWO s x) : N.n71.eval (envIQ s x) = some ((s.P + 16 * s.r) + 8) :=
  (t71 s x).trans (F32O.e81 h)
theorem e72 {s : Sh} {x : Ext} (h : PreWO s x) : N.n72.eval (envIQ s x) = some ((s.P + 16 * s.r) + 12) :=
  (t72 s x).trans (F32O.e82 h)
theorem e73 {s : Sh} {x : Ext} (h : PreWO s x) : N.n73.eval (envIQ s x) = some ((s.A + 16 * s.r) + 8) :=
  (t73 s x).trans (F32O.e83 h)
theorem e75 {s : Sh} {x : Ext} (h : PreWO s x) : N.n75.eval (envIQ s x) = some (if s.n ≤ 4 * s.r then 1 else 0) :=
  (t75 s x).trans (F32O.e86 h)
theorem e80 {s : Sh} {x : Ext} (h : PreWO s x) : N.n80.eval (envIQ s x) = some (if s.n ≤ 4 * s.r + 1 then 1 else 0) :=
  (t80 s x).trans (F32O.e91 h)
theorem e85 {s : Sh} {x : Ext} (h : PreWO s x) : N.n85.eval (envIQ s x) = some (if s.n ≤ 4 * s.r + 2 then 1 else 0) :=
  (t85 s x).trans (F32O.e96 h)
theorem e91 {s : Sh} {x : Ext} (h : PreWO s x) : N.n91.eval (envIQ s x) = some (if s.n ≤ 4 * s.r + 3 then 1 else 0) :=
  (t91 s x).trans (F32O.e102 h)
theorem e92 {s : Sh} {x : Ext} (h : PreWO s x) : N.n92.eval (envIQ s x) = some ((s.P + 16 * s.r) + 4) :=
  (t92 s x).trans (F32O.e103 h)
theorem e93 {s : Sh} {x : Ext} (h : PreWO s x) : N.n93.eval (envIQ s x) = some ((s.A + 16 * s.r) + 4) :=
  (t93 s x).trans (F32O.e104 h)
theorem e94 {s : Sh} {x : Ext} (h : PreWO s x) : N.n94.eval (envIQ s x) = some ((s.P + 16 * s.r) + 8) :=
  (t94 s x).trans (F32O.e106 h)
theorem e95 {s : Sh} {x : Ext} (h : PreWO s x) : N.n95.eval (envIQ s x) = some ((s.P + 16 * s.r) + 12) :=
  (t95 s x).trans (F32O.e107 h)
theorem e96 {s : Sh} {x : Ext} (h : PreWO s x) : N.n96.eval (envIQ s x) = some ((s.A + 16 * s.r) + 12) :=
  (t96 s x).trans (F32O.e108 h)

end Sol.F32Q
