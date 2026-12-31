import Sol.UsBTheorem
import Sol.Instance

/-! The bf16 `hardswish` elementwise kernel compiled for an input with any row stride is correct for every launch
shape meeting `UsLaunch`, as an instance of `Sol.UsB.unops_b16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.UsHardswish
open Sol.UsB
open Sol.UnSym (UCongr)
open Sol.AddSym (BCongr)

def body : Stmt := stmt_of% (include_str "hardswish_bf16_s.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32_Int32_0"

/-- The value stored for one input element `x` (a 16-bit cell). -/
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (CTy.flt .bf16) (CTy.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x) (.const 1077936128)))) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x)) (.const 1042983595))

/-- The value stored in a 32-bit output cell for input elements `x` (low half) and `y` (high half). -/
def pt (x y : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y) (.const 1077936128)))) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y)) (.const 1042983595)) (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x) (.const 1077936128)))) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x)) (.const 1042983595))

instance_of unops_b16_every_element ut pt

end Sol.UsHardswish
