/-! # The GEMM kernel's tile layouts, written from the CuTe layouts (not from the PTX)

The kernel is PR 28's sm_120 GEMM (matmul-tuner fbfb960, bf16, CTA tile 64x64x64, 3 stages,
128 threads in 4 warps, `mma.sync.m16n8k16`). Its tiles in shared memory:

* A's stage `s` (rows `m < 64`, columns `k < 64`, row-major, 128 bytes a row) at byte
  `8192 s + swz (128 m + 2 k)`; B's (rows `n < 64` of `Bᵀ`, the same shape) 24576 bytes on.
* `swz` is CuTe's `Swizzle<3,4,3>` on byte offsets: bits 7..9 (the row within 8) are XORed into
  bits 4..6 (the 16-byte chunk), so the 8 rows an `ldmatrix` reads fall in 8 different banks.

The warp tile: warp `w` owns rows `16 (w % 2) + 32 i + r` (`i < 2`, `r < 16`) and columns
`8 (w / 2) + 16 j + c` (`j < 4`, `c < 8`) of the CTA tile. Its `mma` number `2 j' + ...` follows the
kernel's order (the eight `mma.sync` of one k-step: A fragment `i`, B fragment `j`). -/
namespace Sol.Tc.Gemm

/-- CuTe's `Swizzle<3,4,3>` on a byte offset. -/
def swz (x : Nat) : Nat := x ^^^ ((x >>> 3) &&& 112)

/-- The byte offset of A's element `(m, k)` in stage `s`. -/
def aOff (s m k : Nat) : Nat := 8192 * s + swz (128 * m + 2 * k)

/-- The byte offset of `Bᵀ`'s element `(n, k)` in stage `s`. -/
def bOff (s n k : Nat) : Nat := 24576 + 8192 * s + swz (128 * n + 2 * k)

/-- Row of the CTA tile for warp `w`'s A fragment `i` (`i < 2`), fragment row `r` (`r < 16`). -/
def rowOf (w i r : Nat) : Nat := 16 * (w % 2) + 32 * i + r

/-- Column of the CTA tile for warp `w`'s B fragment `j` (`j < 4`), fragment column `c` (`c < 8`). -/
def colOf (w j c : Nat) : Nat := 8 * (w / 2) + 16 * j + c

end Sol.Tc.Gemm
