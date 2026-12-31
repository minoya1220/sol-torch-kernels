import Sol.UnSymTheorem
import Sol.Instance

/-! The bf16 `hardswish` elementwise kernel is correct for every aligned launch shape, as an instance of
`Sol.UnSym.unop_bf16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.UnHardswish
open Sol.UnSym

def body : Stmt := stmt_of% (include_str "hardswish_bf16.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32_Int32_0"

/-- The value stored for one input element `x` (a 16-bit cell). -/
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (CTy.flt .bf16) (CTy.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x) (.const 1077936128)))) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x)) (.const 1042983595))

/-- The value stored for a 32-bit input pair `c`. -/
def vt (c : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1077936128)))) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c))) (.const 1042983595)) (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1077936128)))) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c))) (.const 1042983595))

instance_of unop_bf16_every_element ut vt

end Sol.UnHardswish
