"""Card experiment, not for merge: how much of attention's time the softmax's exp takes.

    python experiments/attention_exp_cost.py

times the perf shapes at 4 x 16 x 4096^2 with the kernel as it ships and with every exp2
of the online softmax replaced by its argument (wrong output, same everything else). The
gap bounds what overlapping the softmax with the mma, as a warp-specialized kernel would,
can gain.
"""
from statistics import mean

import torch

from sol_eval.cards import this_card
from sol_eval.cases import AttentionCase, make_attention_inputs
from sol_eval.measure import measure, sampled_sm_clock
from sol_eval.ops import OPS
from sol_kernels.attention_fwd import CUTE_DTYPES, LOG2_E, compile_kernel, make_ptr
import cutlass.cute as cute
import cuda.bindings.driver as cuda
from cutlass import Float32

op = OPS["attention_fwd"]
sms = torch.cuda.get_device_properties().multi_processor_count
for d in (64, 128):
    for causal in (False, True):
        case = AttentionCase(4, 16, 16, 4096, 4096, d, torch.bfloat16, causal, seed=1)
        q, k, v = make_attention_inputs(case, torch.Generator("cuda").manual_seed(1))
        flops = op.flops(q, k, v, is_causal=causal, scale=None)
        line = f"D = {d:3} {'causal' if causal else 'full  '}"
        for exp in (True, False):
            compiled = compile_kernel(q.dtype, d, causal, exp=exp)
            lse = torch.empty(q.shape[:3], dtype=torch.float32, device="cuda")

            def fn(q, k, v, *, out):
                p = [make_ptr(e, t.data_ptr(), cute.AddressSpace.gmem, assumed_align=16)
                     for t, e in zip((q, k, v, out, lse), (CUTE_DTYPES[q.dtype],) * 4 + (Float32,))]
                compiled(*p, 4, 16, 16, 4096, 4096, d**-0.5 * LOG2_E,
                         cuda.CUstream(torch.cuda.current_stream().cuda_stream))
                return out

            with sampled_sm_clock() as samples:
                us = measure(fn, (q, k, v), torch.empty_like(q))
            limit = sms * this_card().flops_per_sm_clock["bf16_f32acc"] * mean(samples) * 1e6
            line += f"   {'exp' if exp else 'no exp'}: {us:8.1f} us, compute SoL {flops / us * 1e6 / limit:.3f}"
        print(line)
