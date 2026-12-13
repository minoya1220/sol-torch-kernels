"""The tensor-core rates in sol_eval/cards.py, which compute SoL divides by. Needs a GPU."""

import pytest
import torch

from sol_eval.cards import this_card
from sol_eval.mma_peak import flops_per_sm_clock

pytestmark = pytest.mark.skipif(not torch.cuda.is_available(), reason="needs a GPU")


@pytest.mark.parametrize("dtype, key", [(torch.bfloat16, "bf16_f32acc"), (torch.float16, "fp16_f32acc")])
def test_the_card_table_matches_an_mma_loop(dtype, key):
    # The table's rate comes from NVIDIA's figures for other cards of the same architecture.
    # A loop of the kernel's own instruction should reach it to within 5%: below, the table
    # is too high for this card; above, compute SoL could pass 1.
    rate = flops_per_sm_clock(dtype)
    assert abs(rate / this_card().flops_per_sm_clock[key] - 1) < 0.05, rate
