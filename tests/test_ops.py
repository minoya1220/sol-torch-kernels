"""The op list on CPU: every elementwise op is checked on some dev cases, and torch's call
takes out= on each of them, as the check calls it. On the card, isnan without an out= form
stopped the whole run at its first speed case."""

import torch

from sol_eval.cases import Case
from sol_eval.ops import OPS


def test_every_elementwise_op_has_dev_cases():
    for name, op in OPS.items():
        assert op.dev_cases(), name


def test_output_is_laid_out_as_the_kernel_was_built_for():
    # A cast of one padded row keeps the row stride past its length; the kernel asserted it.
    op = OPS["to_float32"]
    (x,) = op.make_inputs(Case(1, 25355, torch.bfloat16, layouts=("padded",)), torch.Generator())
    assert op.make_out(x).stride() == torch.ops.aten._to_copy(x, dtype=torch.float32).stride()


def test_reference_takes_the_inputs_as_torch_converts_them():
    # torch adds an fp16 tensor and an int64 one in fp16, where 2^40 is inf
    op = OPS["add"]
    a, b = torch.ones(3, dtype=torch.float16), torch.full((3,), 2**40, dtype=torch.int64)
    assert op.ref64(a, b).isinf().all() and op.torch_fn(a, b).isinf().all()
