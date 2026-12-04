"""An index out of range stops the kernel, as it stops torch's: on the GPU both end in a CUDA
error that leaves the context unusable, so each call runs in a process of its own. The exception
is take_along_dim, which torch never fails: it takes each index modulo n. Needs a GPU."""

import subprocess
import sys

import pytest
import torch

pytestmark = pytest.mark.skipif(not torch.cuda.is_available(), reason="needs a GPU")

CALL = """
import torch
from sol_eval.ops import OPS
op = OPS[{name!r}]
x = torch.randn(64, 100, device="cuda")
index = torch.randint(0, 64, (32, 100), device="cuda")
index[5, 7] = {bad}
inputs = {{"gather": (x, index), "take_along_dim": (x, index), "index_select": (x, index[:, 7].contiguous()),
          "scatter": (x, index, x[:32].contiguous()), "scatter_add": (x, index, x[:32].contiguous()),
          "embedding": (index, x)}}[{name!r}]
options = {{"dim": 0}} if {name!r} != "embedding" else {{}}
if {torch_side}:
    op.torch_call(*inputs, **options)
else:
    op.build(*inputs, **options)(*inputs, out=op.make_out(*inputs, **options))
torch.cuda.synchronize()
"""


def fails(name, bad, torch_side) -> bool:
    code = CALL.format(name=name, bad=bad, torch_side=torch_side)
    return subprocess.run([sys.executable, "-c", code], capture_output=True).returncode != 0


@pytest.mark.parametrize("name", ["gather", "index_select", "scatter", "scatter_add", "embedding"])
@pytest.mark.parametrize("bad", [64, -65])
def test_out_of_range_index_fails_as_torch_does(name, bad):
    assert fails(name, bad, torch_side=True)
    assert fails(name, bad, torch_side=False)


@pytest.mark.parametrize("name", ["gather", "index_select", "embedding"])
def test_negative_index_fails_where_torch_does_not_wrap(name):
    assert fails(name, -1, torch_side=True)
    assert fails(name, -1, torch_side=False)


WRAPS = """
import torch
from sol_eval.ops import OPS
op = OPS["take_along_dim"]
x = torch.randn(64, 100, device="cuda")
index = torch.randint(0, 64, (32, 100), device="cuda")
index[5, :6] = torch.tensor([64, 65, -65, -128, 1000, -1000])
y = op.make_out(x, index, dim=0)
op.build(x, index, dim=0)(x, index, out=y)
assert torch.equal(y, torch.take_along_dim(x, index, 0))
"""


def test_take_along_dim_takes_every_index_modulo_n_as_torch_does():
    """torch's take_along_dim does not fail on an index out of range: it takes it modulo n."""
    run = subprocess.run([sys.executable, "-c", WRAPS], capture_output=True, text=True)
    assert run.returncode == 0, run.stderr[-2000:]
