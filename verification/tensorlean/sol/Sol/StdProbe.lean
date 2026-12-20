import Reconstruct.StmtElab
import Reconstruct.PureCert
import Sol.Conc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert Frontend
/-! The fp32 row standard deviation (`std`) kernel with a 128-lane team per row: the parsed body. Its seventh
parameter (byte 32) is the fp32 correction. -/
namespace Sol.StdProbe
def body : Stmt := stmt_of% (include_str "red128_std.ptx") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_Int_0"
def ps : List ParamSpec := [(0, .w64, true), (8, .w64, true), (16, .w32, true), (20, .w32, true), (24, .w32, true), (28, .w32, true), (32, .w32, false)]
end Sol.StdProbe
