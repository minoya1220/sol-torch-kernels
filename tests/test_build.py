"""add and kda_fwd compile for sm120. Runs without a GPU: CI sets CUTE_DSL_ARCH=sm_120a, so a change
that breaks compiling shows up in CI rather than on the card. `python -m sol_eval.run --all`
compiles every op for every case."""

import torch

from sol_eval import kda
from sol_eval.cases import Case
from sol_eval.ops import OPS


def test_add_builds():
    op = OPS["add"]
    inputs = op.make_inputs(Case(63, 1021, torch.bfloat16, layouts=("offset", "row")), torch.Generator().manual_seed(0))
    assert callable(op.build(*inputs))


def test_kda_fwd_builds():
    op = OPS["kda_fwd"]
    for dim in (64, 128):
        for initial_state in (False, True):
            case = kda.KDACase(2, 3, 45, dim, initial_state)
            assert callable(op.build(*op.make_inputs(case, torch.Generator().manual_seed(0))))
