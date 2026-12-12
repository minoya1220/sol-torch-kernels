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


def test_reference_is_infinite_where_float64_exp_underflows():
    # rule 6: for an infinite dy and a finite x far below 0 the exact gradient is infinite;
    # float64 multiplies inf by an exp that underflowed to 0 and gives NaN. At x = -inf the
    # limit is 0 times inf, and NaN stays.
    x = torch.tensor([-800.0, -1e5, -50.0, float("-inf")], dtype=torch.float64)
    dy = torch.full_like(x, float("inf"))
    for name, sign in [("silu_backward", -1), ("softplus_backward", 1), ("elu_backward", 1)]:
        ref = OPS[name].ref64(dy, x)
        assert (ref[:3] == sign * float("inf")).all(), (name, ref)
        assert ref[3].isnan(), name
        assert OPS[name].ref64(-dy, x)[0] == -sign * float("inf"), name
        assert OPS[name].ref64(torch.ones_like(x), x)[:3].isfinite().all(), name
