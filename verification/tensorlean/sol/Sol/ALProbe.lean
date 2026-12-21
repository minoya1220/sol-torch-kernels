import Reconstruct.StmtElab
import Reconstruct.PureCert
import Sol.Conc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert Frontend
/-! The fp32 row variance and mean (`var_mean`) kernel with a 128-lane team per row: the parsed body.
Its parameters: the input and the two outputs (bytes 0, 8, 16), five integers (bytes 24 to 40), and
two fp32 values, the row length for the mean (byte 44) and the correction (byte 48). -/
namespace Sol.ALProbe
def body : Stmt := stmt_of% (include_str "red128_all.ptx") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_Int32_Int32Int32_Int32_Int32Int32__Float32_0"
def ps : List ParamSpec := [(0, .w64, true), (8, .w64, true), (16, .w32, true), (20, .w32, true), (24, .w32, true),
  (28, .w32, true)]
end Sol.ALProbe
