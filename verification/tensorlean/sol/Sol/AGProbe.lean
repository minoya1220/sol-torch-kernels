import Reconstruct.StmtElab
import Reconstruct.PureCert
import Sol.Conc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert Frontend
/-! The fp32 row `argmax` kernel with a 128-lane team per row: the parsed body.
Its parameters: the input and the int64 output (bytes 0, 8) and five integers (bytes 16 to 32). -/
namespace Sol.AGProbe
def body : Stmt := stmt_of% (include_str "red128_argmax.ptx") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_Int32_Int32Int32_Int32_Int32Int32_0"
def ps : List ParamSpec := [(0, .w64, true), (8, .w64, true), (16, .w32, true), (20, .w32, true), (24, .w32, true),
  (28, .w32, true), (32, .w32, true)]
end Sol.AGProbe
