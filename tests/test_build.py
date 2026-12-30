"""add compiles for sm120. Runs without a GPU: CI sets CUTE_DSL_ARCH=sm_120a, so a change
that breaks compiling shows up in CI rather than on the card. `python -m sol_eval.run --all`
compiles every op for every case."""

import pytest
import torch

from sol_eval.cases import Case, MatmulCase, ReductionCase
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
    for name in ("softmax_fwd", "softmax_bwd", "layer_norm", "rms_norm"):
        op = OPS[name]
        assert callable(op.build(*op.make_inputs(Case(63, 4099, torch.bfloat16, offset=1), torch.Generator().manual_seed(0))))


# the large and the small tile, each operand transposed, a vector width of 1, an epilogue that
# reads an added term, and the matrix-vector path with and without one
@pytest.mark.parametrize("name, case", (
    ("mm", MatmulCase(0, 257, 129, 100, torch.bfloat16)),
    ("mm", MatmulCase(0, 17, 500, 300, torch.float16, "column", "column")),
    ("bmm", MatmulCase(3, 257, 129, 100, torch.bfloat16, "padded", "offset", batch_layout="padded")),
    ("addmm", MatmulCase(0, 257, 129, 100, torch.bfloat16, c_layout="row", alpha=0.5, beta=2.0)),
    ("linear", MatmulCase(0, 1, 300, 511, torch.bfloat16, b_layout="column")),
    ("linear_bias_gelu", MatmulCase(2, 1, 300, 511, torch.bfloat16, b_layout="column", c_layout="row")),
))
def test_matmul_builds(name, case):
    op = OPS[name]
    inputs = op.make_inputs(case, torch.Generator().manual_seed(0))
    assert callable(op.build(*inputs, **op.options(case)))


# The GEMM's offset into out within one batch is a 32-bit product, and the step between batches
# is 64-bit. Operands are small tensors expanded and out is a meta tensor, so nothing big is allocated.
def _operands(L, M, N, K=64):
    a = torch.empty(1, 1, K, dtype=torch.bfloat16).expand(L, M, K)
    b = torch.empty(1, K, 1, dtype=torch.bfloat16).expand(L, K, N)
    return a, b


def _out(shape, stride):
    return torch.empty(1, dtype=torch.bfloat16, device="meta").as_strided(shape, stride)


def test_gemm_out_offsets_within_a_batch_fit_32_bits():
    from sol_kernels.gemm import gemm_builder
    # 46340^2 - 1 is the last offset below 2^31; 46341^2 - 1 is past it
    assert callable(gemm_builder(*_operands(1, 46340, 46340), out_like=_out((1, 46340, 46340), (0, 46340, 1))))
    with pytest.raises(AssertionError, match="within one batch"):
        gemm_builder(*_operands(1, 46341, 46341), out_like=_out((1, 46341, 46341), (0, 46341, 1)))
    with pytest.raises(AssertionError, match="within one batch"):  # a padded row stride
        gemm_builder(*_operands(1, 2**15 + 1, 256), out_like=_out((1, 2**15 + 1, 256), (0, 2**16, 1)))
    # 600 batches of 2048 x 2048 span 2.5e9 elements in all, each batch 4.2e6
    assert callable(gemm_builder(*_operands(600, 2048, 2048),
                                 out_like=_out((600, 2048, 2048), (2048 * 2048, 2048, 1))))


def test_gemv_out_offsets_fit_32_bits():
    # M or N of 1 runs on the reduction builder, whose own check covers the output
    from sol_kernels.gemm import gemm_builder
    a, b = _operands(1, 2**16, 1)
    assert callable(gemm_builder(a, b, out_like=_out((1, 2**16, 1), (0, 2**14, 1))))
    with pytest.raises(AssertionError):
        gemm_builder(a, b, out_like=_out((1, 2**16, 1), (0, 2**16, 1)))
    a, b = _operands(1, 1, 2**16)
    with pytest.raises(AssertionError):
        gemm_builder(a, b, out_like=_out((1, 1, 2**16), (0, 0, 2**16)))
