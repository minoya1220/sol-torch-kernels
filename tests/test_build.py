"""Kernels compile for sm120. Runs without a GPU: CI sets CUTE_DSL_ARCH=sm_120a, so a change
that breaks compiling shows up in CI rather than on the card. `python -m sol_eval.run --all`
compiles every op for every case."""

import pytest
import torch

from sol_eval.cases import AttentionCase, Case, ReductionCase
from sol_eval.ops import OPS


def test_add_builds():
    op = OPS["add"]
    inputs = op.make_inputs(Case(63, 1021, torch.bfloat16, layouts=("offset", "row")), torch.Generator().manual_seed(0))
    assert callable(op.build(*inputs))


def test_reductions_build():
    # one case per kind of variant: rows, columns, the split path, argmax's index, a fused norm
    for name, case in [("sum", ReductionCase((63, 1021), -1, torch.bfloat16, layout="offset")),
                       ("sum", ReductionCase((1021, 63), 0, torch.float16)),
                       ("sum", ReductionCase((63, 65536), 0, torch.float32)),  # 2^16 columns: the 32-bit check per tensor
                       ("var", ReductionCase((2, 2**20 + 3), -1, torch.float32)),
                       ("argmax", ReductionCase((7, 1021, 9), 1, torch.bfloat16, layout="strided")),
                       ("all", ReductionCase((63, 1021), None, torch.bool))]:
        op = OPS[name]
        inputs = op.make_inputs(case, torch.Generator().manual_seed(0))
        assert callable(op.build(*inputs, **op.options(case)))
    for name in ("softmax_fwd", "softmax_bwd", "layer_norm", "rms_norm", "layer_norm_bwd", "rms_norm_bwd", "mean_bwd",
                 "amax_bwd", "var_bwd", "std_bwd", "norm_inf_bwd", "norm2_bwd", "logsumexp_bwd"):
        op = OPS[name]
        assert callable(op.build(*op.make_inputs(Case(63, 4099, torch.bfloat16, offset=1), torch.Generator().manual_seed(0))))
    for name in ("layer_norm_bwd", "rms_norm_bwd"):  # rows too long for the one-pass kernel take two
        op = OPS[name]
        assert callable(op.build(*op.make_inputs(Case(63, 16384, torch.bfloat16), torch.Generator().manual_seed(0))))


# each head dim has its own tile sizes, and causal its own mask
@pytest.mark.parametrize("name", ("attention_fwd", "attention_bwd"))
@pytest.mark.parametrize("head_dim", (64, 128))
@pytest.mark.parametrize("causal", (False, True))
def test_attention_builds(name, head_dim, causal):
    op = OPS[name]
    case = AttentionCase(1, 4, 2, 100, 333, head_dim, torch.bfloat16, causal)
    inputs = op.make_inputs(case, torch.Generator().manual_seed(0))
    assert callable(op.build(*inputs, **op.options(case)))


@pytest.mark.parametrize("dtype", ["BFloat16", "Float16"])
def test_mma_peak_loop_builds(dtype):
    import cutlass
    from sol_eval.mma_peak import compile_loop
    assert compile_loop(getattr(cutlass, dtype)) is not None


def test_every_op_draws_heldout_cases_without_a_seed(monkeypatch):
    monkeypatch.delenv("SOL_HELDOUT_SEED", raising=False)  # seed 4 is the default
    for op in OPS.values():
        assert op.heldout_cases(), op.name
