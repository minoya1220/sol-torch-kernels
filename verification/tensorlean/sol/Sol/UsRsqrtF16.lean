import Sol.UsBTheorem
import Sol.Instance

/-! The f16 `rsqrt` elementwise kernel compiled for an input with any row stride is correct for every launch shape
meeting `UsLaunch`, as an instance of `Sol.UsB.unops_b16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.UsRsqrtF16
open Sol.UsB
open Sol.UnSym (UCongr)
open Sol.AddSym (BCongr)

def body : Stmt := stmt_of% (include_str "rsqrt_f16_s.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf16gmem____Int32_Int32Int32_Int32_0"

/-- The value stored for one input element `x` (a 16-bit cell). -/
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (CTy.flt .f16) (CTy.flt .f32) .w16 .w32) (.app1 (.fun1 .rsqrt { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .f16) .w32 .w16) x))

/-- The value stored in a 32-bit output cell for input elements `x` (low half) and `y` (high half). -/
def pt (x y : SymTerm) : SymTerm := .app2 (.cvtPack .f16x2) (.app1 (.fun1 .rsqrt { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .f16) .w32 .w16) y)) (.app1 (.fun1 .rsqrt { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .f16) .w32 .w16) x))

instance_of unops_b16_every_element ut pt

end Sol.UsRsqrtF16
