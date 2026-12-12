"""The SM clock that compute SoL divides by. Needs a GPU."""

import pytest
import torch

from sol_eval.measure import sampled_sm_clock

pytestmark = pytest.mark.skipif(not torch.cuda.is_available(), reason="needs a GPU")


def test_sm_clock_is_sampled_while_the_block_runs():
    a = torch.randn(4096, 4096, dtype=torch.bfloat16, device="cuda")
    with sampled_sm_clock() as samples:
        for _ in range(50):
            a @ a
        torch.cuda.synchronize()
    clock = torch.cuda.get_device_properties().clock_rate / 1e3  # the driver's maximum, MHz
    assert len(samples) > 1
    assert all(0 < mhz <= clock * 1.2 for mhz in samples), (samples, clock)
