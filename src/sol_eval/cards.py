"""Each card's published limits, the denominators of SoL.

SoL is always against the card's published limit, never a measured or sampled clock: the
published figure is the same on every card of a model, and a card that runs below it shows a
lower SoL. Compute limits are the dense published rate of the exact instruction a kernel
uses (bf16 in with fp32 accumulate is not fp16 accumulate, and a sparse rate is never used).
A figure NVIDIA does not publish is left out, and a kernel that needs it cannot report SoL.

Sources:
  [compare]    https://www.nvidia.com/en-us/geforce/graphics-cards/compare/ ,
               "Compare 50 Series Specs", row "Memory Bandwidth".
  For compute rates, NVIDIA RTX Blackwell GPU Architecture v1.1, Appendix tables, prints
  dense/sparse tensor rates for the RTX 5090, 5080, 5070 Ti and 5070, not the 5060 Ti.
"""

from dataclasses import dataclass, field

import torch


@dataclass(frozen=True)
class Card:
    dram_gbps: float                 # published memory bandwidth, GB/s
    tflops: dict = field(default_factory=dict)  # instruction, such as "bf16_f32acc" -> dense published TFLOPS


CARDS = {
    # [compare] 448 GB/sec. NVIDIA publishes no dense tensor rate for this card (only
    # "759 AI TOPS", unlabeled), so it has no compute limits.
    "RTX 5060 Ti": Card(dram_gbps=448),
}


def this_card() -> Card:
    """The entry for the current GPU, matched on the longest name that its device name holds."""
    name = torch.cuda.get_device_name()
    matches = [key for key in CARDS if key in name]
    if not matches:
        raise KeyError(f"{name} has no published limits in sol_eval/cards.py; add them, with their source")
    return CARDS[max(matches, key=len)]
