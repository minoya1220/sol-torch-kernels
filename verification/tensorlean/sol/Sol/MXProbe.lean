import Reconstruct.StmtElab
import Reconstruct.PureCert
import Sol.Conc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert Frontend
/-! The fp32 row maximum with its index (`max`) kernel with a 128-lane team per row: the parsed body.
Its parameters: the input and the two outputs (bytes 0, 8, 16; the index output is int64) and six
integers (bytes 24 to 44). -/
namespace Sol.MXProbe
def body : Stmt := stmt_of% (include_str "red128_max.ptx") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_Int_0"
def ps : List ParamSpec := [(0, .w64, true), (8, .w64, true), (16, .w64, true), (24, .w32, true), (28, .w32, true),
  (32, .w32, true), (36, .w32, true), (40, .w32, true), (44, .w32, true)]
end Sol.MXProbe
