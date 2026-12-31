import Sol.B16BTheorem
import Sol.Instance

/-! The bf16 `div` elementwise kernel with its second input broadcast along the row is correct for every launch shape
meeting the preconditions, as an instance of `Sol.B16B.bcast_b16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.BcDiv
open Sol.B16B
open Sol.AddSym (BCongr)

def body : Stmt := stmt_of% (include_str "div_bf16_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

/-- The value stored for input elements `x` (of `a`) and `y` (of `b`), 16-bit cells. -/
def ut (x y : SymTerm) : SymTerm := .app1 (.cvtData none {} (CTy.flt .bf16) (CTy.flt .f32) .w16 .w32) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y))

/-- The value stored in 32-bit output cell `j` of a full window, for the first input's cell `x`. -/
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.cvtPack .bf16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.hi .b32) x)) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y)) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.lo .b32) x)) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y))
  | 1 => fun x y => .app2 (.cvtPack .bf16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.hi .b32) x)) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y)) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.lo .b32) x)) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y))
  | 2 => fun x y => .app2 (.cvtPack .bf16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.hi .b32) x)) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y)) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.lo .b32) x)) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y))
  | _ => fun x y => .app2 (.cvtPack .bf16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.hi .b32) x)) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y)) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.lo .b32) x)) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y))

instance_of bcast_b16_every_element ut vf

end Sol.BcDiv
