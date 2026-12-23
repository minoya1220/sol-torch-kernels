import Reconstruct.StmtElab
import Reconstruct.PureCert
open PtxSem.Semantics Frontend

namespace Sol.AddBf16

def ptx : String := include_str "add_bf16.ptx"

def entry : String := "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

def body : Stmt := stmt_of% ptx "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

end Sol.AddBf16
