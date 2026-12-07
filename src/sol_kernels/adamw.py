"""One AdamW step over a list of tensors, in one pass over each parameter, its gradient and
both moments.

The parameters and gradients are bfloat16, float16 or float32; the moments are float32. Each
element takes the steps of torch's fused AdamW (torch.optim.AdamW(fused=True)) in float32:

    p = p - lr * weight_decay * p
    m = beta1 * m + (1 - beta1) * g
    v = beta2 * v + (1 - beta2) * g * g
    p = p - lr / (1 - beta1^step) * m / (sqrt(v) / sqrt(1 - beta2^step) + eps)

with the scalars worked out in float64 on the host, as torch does. The outputs may be the
inputs, for an update in place: each element is read before it is written, by the same thread.

One launch covers up to SLOTS tensors. Each block takes `vec` elements per thread of one
tensor; a block finds its tensor by comparing its index with each tensor's first block, in a
loop unrolled at compile time. Lists of more than SLOTS tensors take several launches.
"""

import math
from functools import lru_cache

import cuda.bindings.driver as cuda
import cutlass
import cutlass.cute as cute
import torch
from cutlass import Float32, Int32
from cutlass.cute.runtime import make_ptr

from sol_kernels.elementwise import CUTE_DTYPES, VECTOR_BYTES

THREADS = 256
SLOTS = 16


@lru_cache(maxsize=None)
def compile_adamw(dtype: torch.dtype):
    t = CUTE_DTYPES[dtype]
    vec = VECTOR_BYTES // 4  # one vector load of each moment
    size = torch.empty(0, dtype=dtype).element_size()
    chunk = THREADS * vec

    @cute.jit
    def step(p_in: tuple, p_out: tuple, i, n, scalars: tuple):
        """Elements i to i + vec - 1 of one tensor, those below n. p_in is (param, grad, m, v)
        and p_out (param, m, v)."""
        decay, beta1, one_minus_beta1, beta2, one_minus_beta2, step_size, bias2_sqrt, eps = scalars
        types = (t, t, Float32, Float32)
        nbytes = (size, size, 4, 4)
        full = i + vec <= n
        x = [cute.make_rmem_tensor(cute.make_layout(vec), ty) for ty in types]
        for k in cutlass.range_constexpr(4):
            if full:
                cute.autovec_copy(cute.make_tensor((p_in[k] + i).align(vec * nbytes[k]), cute.make_layout(vec)), x[k])
            else:
                for e in cutlass.range_constexpr(vec):
                    if i + e < n:
                        x[k][e] = cute.make_tensor(p_in[k] + i + e, cute.make_layout(1))[0]
        y = [cute.make_rmem_tensor(cute.make_layout(vec), ty) for ty in (t, Float32, Float32)]
        out_bytes = (size, 4, 4)
        for e in cutlass.range_constexpr(vec):
            p, g = x[0][e].to(Float32), x[1][e].to(Float32)
            p = p - decay * p
            m = beta1 * x[2][e] + one_minus_beta1 * g
            v = beta2 * x[3][e] + one_minus_beta2 * g * g
            y[0][e] = (p - step_size * m / (cute.math.sqrt(v) / bias2_sqrt + eps)).to(t)
            y[1][e] = m
            y[2][e] = v
        for k in cutlass.range_constexpr(3):
            if full:
                cute.autovec_copy(y[k], cute.make_tensor((p_out[k] + i).align(vec * out_bytes[k]), cute.make_layout(vec)))
            else:
                for e in cutlass.range_constexpr(vec):
                    if i + e < n:
                        cute.make_tensor(p_out[k] + i + e, cute.make_layout(1))[0] = y[k][e]

    @cute.kernel
    def kernel(p_in: tuple, p_out: tuple, sizes: tuple, first_block: tuple, scalars: tuple):
        tidx, _, _ = cute.arch.thread_idx()
        bidx, _, _ = cute.arch.block_idx()
        for s in cutlass.range_constexpr(SLOTS):
            if (bidx >= first_block[s]) & (bidx < first_block[s + 1]):
                i = (bidx - first_block[s]) * chunk + tidx * vec
                step(p_in[s], p_out[s], i, sizes[s], scalars)

    @cute.jit
    def launcher(p_in: tuple, p_out: tuple, sizes: tuple, first_block: tuple, scalars: tuple, stream: cuda.CUstream):
        kernel(p_in, p_out, sizes, first_block, scalars).launch(grid=(first_block[SLOTS], 1, 1), block=(THREADS, 1, 1),
                                                                stream=stream)

    # the pointers assume 16-byte alignment, which the builder checks
    def ptr(ty):
        return make_ptr(ty, 4096, cute.AddressSpace.gmem, assumed_align=16)

    p_in = ((ptr(t), ptr(t), ptr(Float32), ptr(Float32)),) * SLOTS
    p_out = ((ptr(t), ptr(Float32), ptr(Float32)),) * SLOTS
    one = Int32(1)
    return cute.compile(launcher, p_in, p_out, (one,) * SLOTS, (one,) * (SLOTS + 1), (Float32(0.0),) * 8,
                        cuda.CUstream(0)), chunk


def scalars(lr, beta1, beta2, eps, weight_decay, step):
    """The step's float32 scalars, from float64 as torch computes them."""
    return (lr * weight_decay, beta1, 1 - beta1, beta2, 1 - beta2, lr / (1 - beta1**step), math.sqrt(1 - beta2**step), eps)


def adamw_builder(params: list, grads: list, exp_avgs: list, exp_avg_sqs: list):
    """Returns fn(params, grads, exp_avgs, exp_avg_sqs, out=(params', exp_avgs', exp_avg_sqs'),
    lr=, beta1=, beta2=, eps=, weight_decay=, step=), each a list of tensors. step counts from
    1, as torch's does after its increment."""
    dtype = params[0].dtype
    for ts, dt in ((params, dtype), (grads, dtype), (exp_avgs, torch.float32), (exp_avg_sqs, torch.float32)):
        assert len(ts) == len(params) and all(x.dtype == dt and x.is_contiguous() for x in ts)
    shapes = [p.shape for p in params]
    assert all(x.shape == s for ts in (grads, exp_avgs, exp_avg_sqs) for x, s in zip(ts, shapes))
    assert all(p.numel() < 2**31 for p in params)
    compiled, chunk = compile_adamw(dtype)
    e = CUTE_DTYPES[dtype]
    dummy = torch.empty(4, dtype=torch.float32, device=params[0].device)  # for the slots a launch leaves empty

    def ptr(x, ty):
        assert x.data_ptr() % 16 == 0  # the kernel's vector loads and stores
        return make_ptr(ty, x.data_ptr(), cute.AddressSpace.gmem, assumed_align=16)

    def fn(params, grads, exp_avgs, exp_avg_sqs, *, out, lr, beta1, beta2, eps, weight_decay, step):
        assert [p.shape for p in params] == shapes and all(len(o) == len(params) for o in out)
        s = scalars(lr, beta1, beta2, eps, weight_decay, step)
        stream = cuda.CUstream(torch.cuda.current_stream().cuda_stream)
        for start in range(0, len(params), SLOTS):
            group = range(start, min(start + SLOTS, len(params)))
            p_in, p_out, sizes, first = [], [], [], [0]
            for j in range(SLOTS):
                if start + j in group:
                    k = start + j
                    p_in.append((ptr(params[k], e), ptr(grads[k], e), ptr(exp_avgs[k], Float32),
                                 ptr(exp_avg_sqs[k], Float32)))
                    p_out.append((ptr(out[0][k], e), ptr(out[1][k], Float32), ptr(out[2][k], Float32)))
                    sizes.append(params[k].numel())
                else:
                    p_in.append((ptr(dummy, e), ptr(dummy, e), ptr(dummy, Float32), ptr(dummy, Float32)))
                    p_out.append((ptr(dummy, e), ptr(dummy, Float32), ptr(dummy, Float32)))
                    sizes.append(0)
                first.append(first[-1] + -(-sizes[-1] // chunk))
            if first[-1]:
                compiled(tuple(p_in), tuple(p_out), tuple(sizes), tuple(first), s, stream)
        return out

    return fn
