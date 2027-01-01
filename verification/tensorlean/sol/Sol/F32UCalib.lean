import Sol.F32UKernels
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the fp32 one-input proof: the per-kernel checks it rests on must fail on
deliberately wrong builds (vector lanes swapped, window stride halved, second tail element using abs)
and on a kernel paired with the wrong operation. Every `theorem` below must fail to build. -/
namespace Sol.F32UCalib
open Sol.F32U Sol.F32U.N

def mutLane : Stmt := stmt% (mutate (include_str "neg_f32.ptx") 97 "[%rd27], {%r33, %r34, %r37, %r38}" "[%rd27], {%r34, %r33, %r37, %r38}")
def mutWindow : Stmt := stmt% (mutate (include_str "neg_f32.ptx") 59 "%r18, %r17, 2" "%r18, %r17, 1")
def mutTail : Stmt := stmt% (mutate (include_str "neg_f32.ptx") 116 "neg.f32" "abs.f32")

#eval (kernel Sol.UnNegF32.ut).runs Sol.UnNegF32.body (kernel Sol.UnNegF32.ut).vec
#eval (kernel Sol.UnNegF32.ut).runs mutLane (kernel Sol.UnNegF32.ut).vec
#eval (kernel Sol.UnNegF32.ut).runs mutWindow (kernel Sol.UnNegF32.ut).vec
#eval (kernel Sol.UnNegF32.ut).runs mutTail ((kernel Sol.UnNegF32.ut).tailP 2)
#eval (kernel Sol.UnNegF32.ut).runs Sol.UnAbsF32.body (kernel Sol.UnNegF32.ut).vec

set_option maxRecDepth 100000 in
theorem lane_vec : (kernel Sol.UnNegF32.ut).runs mutLane (kernel Sol.UnNegF32.ut).vec = true := by
  decide
set_option maxRecDepth 100000 in
theorem window_vec : (kernel Sol.UnNegF32.ut).runs mutWindow (kernel Sol.UnNegF32.ut).vec = true := by
  decide
set_option maxRecDepth 100000 in
theorem tail_two : (kernel Sol.UnNegF32.ut).runs mutTail ((kernel Sol.UnNegF32.ut).tailP 2) = true := by
  decide
set_option maxRecDepth 100000 in
theorem abs_as_neg : (kernel Sol.UnNegF32.ut).runs Sol.UnAbsF32.body (kernel Sol.UnNegF32.ut).vec = true := by
  decide
end Sol.F32UCalib
