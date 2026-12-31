# mma.sync bf16 rounding on sm_120, bit for bit (25 December 2026)

PR 39's tolerance theorem (`gemm_tol`) assumes how the tensor core rounds. The PTX ISA leaves that
open. The TensorLean fork takes MMA-Sim's model (arXiv:2511.10909): products exact, every term cut
toward zero 25 bits below the largest exponent, the sum cut toward zero to f32. MMA-Sim checked it on
Hopper and datacenter Blackwell, not on sm_120. This check runs it on an RTX 5060 Ti (`sm_120a`).

## What runs

`run.sh` generates inputs (`gen.py`, seed 4), runs one
`mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32` per test on the card (`gpu.py`, compiled with
NVRTC to an `sm_120a` cubin), and compares every output bit for bit with an exact integer emulation
(`emul.py`) of the model and 16 alternatives: other cut points F = 22 to 28, round to nearest, the
true product exponent, sums in chunks of 4 or 8, exact sums, flush to zero, and the sm_120 rule below.

Inputs: 3,936 mmas (503,808 outputs) in 11 kinds: small integers (exact), normal, wide exponent
spread, one large term per row with the rest near the cut point, exact cancellation of the two
largest products, large terms in one k-half only, near-underflow products (three kinds, one with a
tiny f32 C), products near 2^127, and a nonzero C.

## Result

| Model | Outputs that match |
|---|---|
| MMA-Sim's FDA(25), round toward zero (the fork's `fusedDotAdd 25`) | 503,605 of 503,808 |
| The same, alignment exponent at least -133 (`fusedDotAddFloor 25 24 .bf16 (-133)`) | **503,808 of 503,808** |
| Best other alternative (F25 with flush-to-zero inputs) | 503,605 |

Every alternative but the two FDA(25) forms misses tens of thousands of outputs, so the inputs
separate the candidates. All 203 misses of MMA-Sim's model are outputs whose terms all lie below about
2^-132. On those the card cuts terms to a multiple of 2^-158 where the model cuts finer: the alignment
exponent never drops below -133. A search over the floor (2^-149 to 2^-164) on the first run matched
the miss set at 2^-158 only; the third run, with two more near-underflow input kinds, confirmed it on
every output.

## Effect on the proof

The difference only coarsens the cut of terms that are already tiny: each term moves by at most
max(2^(emax-25), 2^-158). The fork's error bound for one mma already pads every term's exponent by
`padM >= 2^-126`, so the same bound holds for the sm_120 rule (`abs_fusedDotAddFloor_sub_le`, the fork's
proof with one more premise). `gemm_tol` now assumes `MmaBf16 U`: MMA-Sim's model or the sm_120 one.
Its bound is unchanged.

Runs: 20261225T102001Z-67912022, 20261225T103718Z-67914028, 20261225T105611Z-67915022
(RTX 5060 Ti, torch 2.15.0, NVRTC 13.2), $0.032 in all.
