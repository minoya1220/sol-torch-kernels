import Reconstruct.StmtElab
open PtxSem.Semantics

/-! The GEMM kernel of PR 28 (matmul-tuner fbfb960; bf16, CTA tile 64x64x64, 3 stages, 128 threads),
sm_120a PTX as dumped on CPU with `CUTE_DSL_ARCH=sm_120a CUTE_DSL_KEEP=ptx`, parsed and structured by
TensorLean's own frontend. -/
namespace Sol.Tc.Gemm

def ptx : String := include_str "gemm_bf16_64x64x64_st3.ptx"

def body : Stmt := stmt_of% ptx "kernel_cutlass_kernel_tensorptrbf16gmemalign16odiv8div81div8_tensorptrbf16gmemalign16odiv8div81div8_tensorptrbf16gmemalign16odiv81div8__TiledCopy_TilerMN161641_TVLayouttiled8168128116_Cop_0"

/-- The kernel's instructions in program order (`GInstr.order`), structure dropped. -/
def flat : Stmt → List GInstr
  | .skip => []
  | .instr g => [g]
  | .seq a b => flat a ++ flat b
  | .ite _ a b => flat a ++ flat b
  | .doWhile b _ => flat b

end Sol.Tc.Gemm
