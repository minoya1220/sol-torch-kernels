"""Each card's limits, the denominators of SoL.

Bandwidth SoL is against the card's published memory bandwidth, never a measured or
sampled memory clock: it is the same on every card of a model. Compute SoL is against
SMs × the FLOPs one SM does per clock on the exact instruction the kernel uses (dense, never
a sparse rate) × the SM clock sampled while the kernel was timed, as the owner set it: a
kernel is measured against the clock it actually ran at.

Sources:
  [compare]    https://www.nvidia.com/en-us/geforce/graphics-cards/compare/ ,
               "Compare 50 Series Specs", row "Memory Bandwidth".
  [whitepaper] NVIDIA RTX Blackwell GPU Architecture v1.1, Appendix tables 3 to 6:
               https://images.nvidia.com/aem-dam/Solutions/geforce/blackwell/nvidia-rtx-blackwell-gpu-architecture.pdf
               "Peak BF16 Tensor TFLOPS with FP32 Accumulate" (dense, the first figure),
               at the GPU Boost Clock. "Peak FP16 Tensor TFLOPS with FP32 Accumulate" equals it
               (RTX 5090: 209.5 for both). Over SMs × boost clock it is 512 FLOPs per SM per
               clock on every card listed: RTX 5090 209.5 / (170 × 2.407 GHz), RTX 5080
               112.6 / (84 × 2.617), RTX 5070 Ti 87.9 / (70 × 2.452), RTX 5070 61.7 /
               (48 × 2.512). The 5060 Ti is the same architecture; NVIDIA publishes no tensor
               rate for it.
"""

from dataclasses import dataclass, field

import torch


@dataclass(frozen=True)
class Card:
    dram_gbps: float                 # published memory bandwidth, GB/s
    flops_per_sm_clock: dict = field(default_factory=dict)  # instruction, such as "bf16_f32acc" -> dense FLOPs per SM per clock


CARDS = {
    # [compare] 448 GB/sec. [whitepaper] 512 bf16 or fp16 FLOPs with fp32 accumulate per SM per clock.
    "RTX 5060 Ti": Card(dram_gbps=448, flops_per_sm_clock={"bf16_f32acc": 512, "fp16_f32acc": 512}),
}


def this_card() -> Card:
    """The entry for the current GPU, matched on the longest name that its device name holds."""
    name = torch.cuda.get_device_name()
    matches = [key for key in CARDS if key in name]
    if not matches:
        raise KeyError(f"{name} has no limits in sol_eval/cards.py; add them, with their source")
    return CARDS[max(matches, key=len)]
