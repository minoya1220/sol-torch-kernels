# Precision policy

How the harness decides whether a kernel's result is accurate enough. The owner approved these rules. Each one is something a stream can check without the owner.

1. **Reference:** torch's own op, computed in float64. Write the formula out only where torch has no op for it, or where torch's float64 op breaks rule 6 on special values. Torch's op at the input's dtype is the speed baseline.
2. **Accumulation:** every sum and matmul accumulates in at least fp32. Anything lower fails, whatever the bound says.
3. **Scale:** error is measured in ulp of the values the algorithm actually rounds, not of the final result. When those differ, fix the scale, as the KDA floor did. Never raise K for one case.
4. **Tolerance:** K × torch's error where torch exists. Otherwise a fixed ulp count set from a CPU emulation of a correct fp32 algorithm, with a margin of at least 2x over its worst case.
5. **Proof both ways:** every bound ships with a test where the correct algorithm passes and the known cheats fail by at least 2x: lower-precision accumulation, per-step low-precision state, wrong operation order.
6. **Special values and discrete outputs:** inf and NaN follow the math. Where torch is NaN and the math is finite, the math wins. Discrete outputs match exactly, with torch's documented tie rule.
7. **Bounds that grow with size:** only where a correct fp32 algorithm's error provably grows, and only as fast as it grows.
8. **Share of elements that differ from torch** (added in PR 14 as a default pick, for the owner's review): a bf16 or fp16 output of 256 elements or more, from an elementwise op of the relative rule, fails if more than 1% of its elements differ from torch's. It catches a kernel that rounds every step to the output's own 16-bit type, which rule 4's per-element bound cannot see on bf16. On the card a correct kernel differed on at most 0.018% of elements, and that cheat on at least 11.3% (`review-pr14/mismatch/`). Ops whose CUDA kernel in torch rounds its own steps to the 16-bit type (tanh_backward, sigmoid_backward, softsign) are exempt, since a kernel that follows rule 2 differs from them on up to 79% of elements.

**When a stream can decide alone:** a bound change that keeps rules 1 to 7 and comes with emulation evidence and the rule 5 test. It still goes in the PR description as a harness change for the owner's review. Anything outside the rules comes to the owner.
