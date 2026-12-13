"""kda_fwd's split path does the fused kernel's arithmetic with its roundings, so on the card
its output equals the fused kernel's bit for bit. That catches a race or a wrong alias in the
split path's shared memory, which the error bound might let through. At d = 128 kda_fwd takes
the split path at every dev case, so this is also where the fused kernel is checked there."""

import pytest
import torch

from sol_eval import kda
from sol_kernels.kda_fwd import kda_fwd_builder

pytestmark = pytest.mark.skipif(not torch.cuda.is_available(), reason="needs a GPU")


@pytest.mark.parametrize("dim", [64, 128])
@pytest.mark.parametrize("initial_state", [False, True])
@pytest.mark.parametrize("batch, heads, T", [(1, 3, 1000), (4, 16, 100)])  # partial last chunks
def test_split_path_equals_fused(dim, initial_state, batch, heads, T):
    case = kda.KDACase(batch, heads, T, dim, initial_state)
    x = [t.cuda() for t in kda.make_inputs(case, torch.Generator().manual_seed(0))]
    outs = []
    for split in (False, True):
        out = kda.make_out(*x)
        kda_fwd_builder(*x, split=split)(*x, out=out)
        outs.append(out)
    torch.cuda.synchronize()
    for fused, split in zip(*outs):
        assert torch.equal(fused, split)
