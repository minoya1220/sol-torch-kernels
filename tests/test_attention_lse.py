"""The log-sum-exp the attention kernel writes for the backward. The harness checks O; this
checks the second output. Needs a GPU."""

import pytest
import torch

from sol_eval.cases import AttentionCase, make_attention_inputs
from sol_kernels.attention_fwd import attention_fwd_builder

pytestmark = pytest.mark.skipif(not torch.cuda.is_available(), reason="needs a GPU")


@pytest.mark.parametrize("dtype", (torch.bfloat16, torch.float16))
@pytest.mark.parametrize("values", ("normal", "wide"))
@pytest.mark.parametrize("causal", (False, True))
def test_lse_matches_float64(dtype, values, causal):
    case = AttentionCase(2, 8, 2, 257, 1000, 128, dtype, causal, scale=0.2, values=values)
    q, k, v = make_attention_inputs(case, torch.Generator("cuda").manual_seed(0))
    lse = torch.empty(q.shape[:3], dtype=torch.float32, device="cuda")
    attention_fwd_builder(q, k, v, is_causal=causal, scale=0.2)(q, k, v, out=torch.empty_like(q), lse=lse)

    kt = k.double().repeat_interleave(4, dim=1).transpose(-1, -2)
    s, sizes = q.double() @ kt * 0.2, q.double().abs() @ kt.abs() * 0.2
    if causal:
        masked = torch.ones(257, 1000, dtype=torch.bool, device="cuda").tril().logical_not()
        s.masked_fill_(masked, float("-inf"))
        sizes.masked_fill_(masked, 0)
    m = s.amax(dim=-1)
    ref = m + (s - m[..., None]).exp().sum(dim=-1).log()
    # The backward recomputes P = exp(S - lse), so an error d in lse scales P by exp(d): under
    # 1/32 of an ulp of the input dtype, it stays out of P's rounding. On top of that, the float32
    # scores the lse comes from are exact only to some eps32 times the sum of their terms' sizes,
    # which matters for wide scores: a float32 CPU emulation of the kernel's lse reaches 2.3 of
    # those units on these cases, and 8 leaves room for the tensor cores' own rounding.
    bound = torch.finfo(dtype).eps / 32 + 8 * torch.finfo(torch.float32).eps * sizes.amax(dim=-1)
    assert ((lse.double() - ref).abs() / bound).max().item() < 1
    # rule 5: an lse kept in the input dtype fails by 2x or more
    assert ((lse.to(dtype).double() - ref).abs() / bound).max().item() >= 2
