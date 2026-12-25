# CUDA source for the mma check: one mma.sync.m16n8k16.row.col.f32.bf16.bf16.f32 per warp.
# A: per mma 16x16 bf16 bits, row-major [m][k]; B: 8x16 [n][k]; C, D: 16x8 f32 [m][n].
SRC = r'''
#define PK(lo, hi) ((unsigned)(lo) | ((unsigned)(hi) << 16))
extern "C" __global__ void mma_bf16(const unsigned short* A, const unsigned short* B,
                                    const float* C, float* D, int n) {
  int w = blockIdx.x * (blockDim.x / 32) + threadIdx.x / 32;
  if (w >= n) return;
  int lane = threadIdx.x % 32, g = lane >> 2, t = lane & 3;
  const unsigned short* a = A + w * 256;
  const unsigned short* b = B + w * 128;
  const float* c = C + w * 128;
  float* d = D + w * 128;
  unsigned a0 = PK(a[g * 16 + 2 * t], a[g * 16 + 2 * t + 1]);
  unsigned a1 = PK(a[(g + 8) * 16 + 2 * t], a[(g + 8) * 16 + 2 * t + 1]);
  unsigned a2 = PK(a[g * 16 + 2 * t + 8], a[g * 16 + 2 * t + 9]);
  unsigned a3 = PK(a[(g + 8) * 16 + 2 * t + 8], a[(g + 8) * 16 + 2 * t + 9]);
  unsigned b0 = PK(b[g * 16 + 2 * t], b[g * 16 + 2 * t + 1]);
  unsigned b1 = PK(b[g * 16 + 2 * t + 8], b[g * 16 + 2 * t + 9]);
  float c0 = c[g * 8 + 2 * t], c1 = c[g * 8 + 2 * t + 1];
  float c2 = c[(g + 8) * 8 + 2 * t], c3 = c[(g + 8) * 8 + 2 * t + 1];
  float d0, d1, d2, d3;
  asm volatile("mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32 "
               "{%0,%1,%2,%3}, {%4,%5,%6,%7}, {%8,%9}, {%10,%11,%12,%13};"
               : "=f"(d0), "=f"(d1), "=f"(d2), "=f"(d3)
               : "r"(a0), "r"(a1), "r"(a2), "r"(a3), "r"(b0), "r"(b1),
                 "f"(c0), "f"(c1), "f"(c2), "f"(c3));
  d[g * 8 + 2 * t] = d0; d[g * 8 + 2 * t + 1] = d1;
  d[(g + 8) * 8 + 2 * t] = d2; d[(g + 8) * 8 + 2 * t + 1] = d3;
}
'''
