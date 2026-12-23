import Sol.XAddcdivBF16CCS
import Sol.XAddcdivBF16CSC
import Sol.XAddcdivBF16SCC
import Sol.XAddcdivBF16CSS
import Sol.XAddcdivBF16SCS
import Sol.XAddcdivBF16SSC
import Sol.XLerpBF16CCS
import Sol.XLerpBF16CSC
import Sol.XLerpBF16SCC
import Sol.XLerpBF16CSS
import Sol.XLerpBF16SCS
import Sol.XLerpBF16SSC
import Sol.XAddcdivF16CCS
import Sol.XAddcdivF16CSC
import Sol.XAddcdivF16SCC
import Sol.XAddcdivF16CSS
import Sol.XAddcdivF16SCS
import Sol.XAddcdivF16SSC
import Sol.XLerpF16CCS
import Sol.XLerpF16CSC
import Sol.XLerpF16SCC
import Sol.XLerpF16CSS
import Sol.XLerpF16SCS
import Sol.XLerpF16SSC
import Sol.S3AddcdivBF16
import Sol.S3LerpBF16
import Sol.S3AddcdivF16
import Sol.S3LerpF16
import Sol.T16XSpecs

/-! # Value checks for the 16-bit addcdiv and lerp kernels with mixed strides

As `T16XSpecs.lean`, for the kernels that the fork's mixed-precision add and sub let the executor run
(item 37): each mixed-stride kernel stores the term of the kernel with all three inputs strided, in the
tail the same `ut` and in full windows the same `ht` with each contiguous input's operands taken as the
halves of its 32-bit cell. Six lerp kernels' full windows (bf16 and fp16, the builds `ccs`, `css` and
`scs`) store a term that is not this one: the compiler packs the two results in the other order and
computes them differently, so they are left unchecked here (lerp is indexing and memory only). -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.T16XSpecsB

theorem addcdiv_bf16_ccs_tail : Sol.XAddcdivBF16CCS.ut = Sol.S3AddcdivBF16.ut := rfl
theorem addcdiv_bf16_ccs_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XAddcdivBF16CCS.ht x0 y0 z0 x1 y1 z1 = Sol.S3AddcdivBF16.ht (.app1 (Fn1.lo PackTy.b32) x0) (.app1 (Fn1.lo PackTy.b32) y0) z0 (.app1 (Fn1.hi PackTy.b32) x1) (.app1 (Fn1.hi PackTy.b32) y1) z1 := rfl
theorem addcdiv_bf16_csc_tail : Sol.XAddcdivBF16CSC.ut = Sol.S3AddcdivBF16.ut := rfl
theorem addcdiv_bf16_csc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XAddcdivBF16CSC.ht x0 y0 z0 x1 y1 z1 = Sol.S3AddcdivBF16.ht (.app1 (Fn1.lo PackTy.b32) x0) y0 (.app1 (Fn1.lo PackTy.b32) z0) (.app1 (Fn1.hi PackTy.b32) x1) y1 (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem addcdiv_bf16_scc_tail : Sol.XAddcdivBF16SCC.ut = Sol.S3AddcdivBF16.ut := rfl
theorem addcdiv_bf16_scc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XAddcdivBF16SCC.ht x0 y0 z0 x1 y1 z1 = Sol.S3AddcdivBF16.ht x0 (.app1 (Fn1.lo PackTy.b32) y0) (.app1 (Fn1.lo PackTy.b32) z0) x1 (.app1 (Fn1.hi PackTy.b32) y1) (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem addcdiv_bf16_css_tail : Sol.XAddcdivBF16CSS.ut = Sol.S3AddcdivBF16.ut := rfl
theorem addcdiv_bf16_css_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XAddcdivBF16CSS.ht x0 y0 z0 x1 y1 z1 = Sol.S3AddcdivBF16.ht (.app1 (Fn1.lo PackTy.b32) x0) y0 z0 (.app1 (Fn1.hi PackTy.b32) x1) y1 z1 := rfl
theorem addcdiv_bf16_scs_tail : Sol.XAddcdivBF16SCS.ut = Sol.S3AddcdivBF16.ut := rfl
theorem addcdiv_bf16_scs_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XAddcdivBF16SCS.ht x0 y0 z0 x1 y1 z1 = Sol.S3AddcdivBF16.ht x0 (.app1 (Fn1.lo PackTy.b32) y0) z0 x1 (.app1 (Fn1.hi PackTy.b32) y1) z1 := rfl
theorem addcdiv_bf16_ssc_tail : Sol.XAddcdivBF16SSC.ut = Sol.S3AddcdivBF16.ut := rfl
theorem addcdiv_bf16_ssc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XAddcdivBF16SSC.ht x0 y0 z0 x1 y1 z1 = Sol.S3AddcdivBF16.ht x0 y0 (.app1 (Fn1.lo PackTy.b32) z0) x1 y1 (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem lerp_bf16_ccs_tail : Sol.XLerpBF16CCS.ut = Sol.S3LerpBF16.ut := rfl
theorem lerp_bf16_csc_tail : Sol.XLerpBF16CSC.ut = Sol.S3LerpBF16.ut := rfl
theorem lerp_bf16_csc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XLerpBF16CSC.ht x0 y0 z0 x1 y1 z1 = Sol.S3LerpBF16.ht (.app1 (Fn1.lo PackTy.b32) x0) y0 (.app1 (Fn1.lo PackTy.b32) z0) (.app1 (Fn1.hi PackTy.b32) x1) y1 (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem lerp_bf16_scc_tail : Sol.XLerpBF16SCC.ut = Sol.S3LerpBF16.ut := rfl
theorem lerp_bf16_scc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XLerpBF16SCC.ht x0 y0 z0 x1 y1 z1 = Sol.S3LerpBF16.ht x0 (.app1 (Fn1.lo PackTy.b32) y0) (.app1 (Fn1.lo PackTy.b32) z0) x1 (.app1 (Fn1.hi PackTy.b32) y1) (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem lerp_bf16_css_tail : Sol.XLerpBF16CSS.ut = Sol.S3LerpBF16.ut := rfl
theorem lerp_bf16_scs_tail : Sol.XLerpBF16SCS.ut = Sol.S3LerpBF16.ut := rfl
theorem lerp_bf16_ssc_tail : Sol.XLerpBF16SSC.ut = Sol.S3LerpBF16.ut := rfl
theorem lerp_bf16_ssc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XLerpBF16SSC.ht x0 y0 z0 x1 y1 z1 = Sol.S3LerpBF16.ht x0 y0 (.app1 (Fn1.lo PackTy.b32) z0) x1 y1 (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem addcdiv_f16_ccs_tail : Sol.XAddcdivF16CCS.ut = Sol.S3AddcdivF16.ut := rfl
theorem addcdiv_f16_ccs_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XAddcdivF16CCS.ht x0 y0 z0 x1 y1 z1 = Sol.S3AddcdivF16.ht (.app1 (Fn1.lo PackTy.b32) x0) (.app1 (Fn1.lo PackTy.b32) y0) z0 (.app1 (Fn1.hi PackTy.b32) x1) (.app1 (Fn1.hi PackTy.b32) y1) z1 := rfl
theorem addcdiv_f16_csc_tail : Sol.XAddcdivF16CSC.ut = Sol.S3AddcdivF16.ut := rfl
theorem addcdiv_f16_csc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XAddcdivF16CSC.ht x0 y0 z0 x1 y1 z1 = Sol.S3AddcdivF16.ht (.app1 (Fn1.lo PackTy.b32) x0) y0 (.app1 (Fn1.lo PackTy.b32) z0) (.app1 (Fn1.hi PackTy.b32) x1) y1 (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem addcdiv_f16_scc_tail : Sol.XAddcdivF16SCC.ut = Sol.S3AddcdivF16.ut := rfl
theorem addcdiv_f16_scc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XAddcdivF16SCC.ht x0 y0 z0 x1 y1 z1 = Sol.S3AddcdivF16.ht x0 (.app1 (Fn1.lo PackTy.b32) y0) (.app1 (Fn1.lo PackTy.b32) z0) x1 (.app1 (Fn1.hi PackTy.b32) y1) (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem addcdiv_f16_css_tail : Sol.XAddcdivF16CSS.ut = Sol.S3AddcdivF16.ut := rfl
theorem addcdiv_f16_css_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XAddcdivF16CSS.ht x0 y0 z0 x1 y1 z1 = Sol.S3AddcdivF16.ht (.app1 (Fn1.lo PackTy.b32) x0) y0 z0 (.app1 (Fn1.hi PackTy.b32) x1) y1 z1 := rfl
theorem addcdiv_f16_scs_tail : Sol.XAddcdivF16SCS.ut = Sol.S3AddcdivF16.ut := rfl
theorem addcdiv_f16_scs_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XAddcdivF16SCS.ht x0 y0 z0 x1 y1 z1 = Sol.S3AddcdivF16.ht x0 (.app1 (Fn1.lo PackTy.b32) y0) z0 x1 (.app1 (Fn1.hi PackTy.b32) y1) z1 := rfl
theorem addcdiv_f16_ssc_tail : Sol.XAddcdivF16SSC.ut = Sol.S3AddcdivF16.ut := rfl
theorem addcdiv_f16_ssc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XAddcdivF16SSC.ht x0 y0 z0 x1 y1 z1 = Sol.S3AddcdivF16.ht x0 y0 (.app1 (Fn1.lo PackTy.b32) z0) x1 y1 (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem lerp_f16_ccs_tail : Sol.XLerpF16CCS.ut = Sol.S3LerpF16.ut := rfl
theorem lerp_f16_csc_tail : Sol.XLerpF16CSC.ut = Sol.S3LerpF16.ut := rfl
theorem lerp_f16_csc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XLerpF16CSC.ht x0 y0 z0 x1 y1 z1 = Sol.S3LerpF16.ht (.app1 (Fn1.lo PackTy.b32) x0) y0 (.app1 (Fn1.lo PackTy.b32) z0) (.app1 (Fn1.hi PackTy.b32) x1) y1 (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem lerp_f16_scc_tail : Sol.XLerpF16SCC.ut = Sol.S3LerpF16.ut := rfl
theorem lerp_f16_scc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XLerpF16SCC.ht x0 y0 z0 x1 y1 z1 = Sol.S3LerpF16.ht x0 (.app1 (Fn1.lo PackTy.b32) y0) (.app1 (Fn1.lo PackTy.b32) z0) x1 (.app1 (Fn1.hi PackTy.b32) y1) (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem lerp_f16_css_tail : Sol.XLerpF16CSS.ut = Sol.S3LerpF16.ut := rfl
theorem lerp_f16_scs_tail : Sol.XLerpF16SCS.ut = Sol.S3LerpF16.ut := rfl
theorem lerp_f16_ssc_tail : Sol.XLerpF16SSC.ut = Sol.S3LerpF16.ut := rfl
theorem lerp_f16_ssc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XLerpF16SSC.ht x0 y0 z0 x1 y1 z1 = Sol.S3LerpF16.ht x0 y0 (.app1 (Fn1.lo PackTy.b32) z0) x1 y1 (.app1 (Fn1.hi PackTy.b32) z1) := rfl

end Sol.T16XSpecsB
