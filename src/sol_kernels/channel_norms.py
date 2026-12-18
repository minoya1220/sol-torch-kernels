"""group_norm and batch_norm forward, for an (N, C, *spatial) input.

Both normalize over other dims than the last: group_norm over each group of C / groups
channels and the spatial dims, batch_norm over N and the spatial dims of each channel. Their
weight and bias are per channel, so the channel varies inside group_norm's reduced elements,
and the reduction builder's fused epilogue, which runs over one line of the reduced elements,
cannot apply them. Each is two kernels instead, as torch's CUDA kernels are: the statistics on
the reduction builder (Welford's variance and a plain sum for the mean, as layer_norm), then
y = (x - mean) rstd w + b on the elementwise builder, with the statistics kept in float32.

group_norm on a channels-last input takes its statistics in two steps. A group's elements
there are lines of C / groups channels, one per pixel, and the builder gives each group one
team that walks the lines one after another: with 2 channels per group, one thread folded
3276 pixels into one serial chain and missed the error bound (in a CPU emulation of the
kernel's order). So the first step reduces each channel over the pixels, where neighbouring
channels are neighbouring outputs (the builder's outer mode), and stores the Welford states;
the second merges each group's channel states.
"""

from dataclasses import replace

import torch
from cutlass import Float32

from sol_kernels.elementwise import elementwise_builder
from sol_kernels.reduction import reduction_builder
from sol_kernels.reduction_ops import LAYER_NORM, WELFORD, ReductionOp, layer_norm_finish, welford_sum_combine

# mean and rstd twice: float32 for the second kernel, then in the dtype torch returns them in
# (group_norm's are the input's dtype). batch_norm's are float32 and it stores the first two.
NORM_STATS = replace(LAYER_NORM, name="norm_stats", finish=lambda s, n, p: layer_norm_finish(s, n, p) * 2, epilogue=None)
# a channel's Welford state (count, mean, M2, sum) as it is, and the merge of a group's states.
# The count of a group's elements is exact in float32 below 2^24.
CHANNEL_STATES = replace(NORM_STATS, name="channel_states", finish=lambda s, n, p: s)
GROUP_STATS = ReductionOp("group_stats", WELFORD + (Float32,), NORM_STATS.init, lambda s, xs, i: welford_sum_combine(s, xs),
                          welford_sum_combine, lambda s, n, p: layer_norm_finish(s, s[0], p) * 2, None, reduce_inputs=4)


def normalize(x, mean, rstd, w, b):
    return (x - mean) * rstd * w + b


def group_norm_fwd_builder(x: torch.Tensor, w: torch.Tensor, b: torch.Tensor, *, groups: int, eps: float):
    """torch.native_group_norm(x, w, b, N, C, HxW, groups, eps). Returns fn(x, w, b, out=)
    for out = (y, mean, rstd), mean and rstd of shape (N, groups)."""
    n, c = x.shape[:2]
    spatial = (1,) * (x.dim() - 2)

    def grouped(t):  # (N, groups, C / groups, *spatial), a view of any (N, C, *spatial) tensor
        return t.unflatten(1, (groups, c // groups))

    def per_group(t):  # (N, groups) broadcast over each group's elements
        return t.view(n, groups, 1, *spatial)

    def per_channel(t):
        return t.view(groups, c // groups, *spatial)

    y_like, mean_like, rstd_like = torch.native_group_norm(x.to("meta"), w.to("meta"), b.to("meta"), n, c,
                                                           x[0, 0].numel() if n * c else 0, groups, eps)
    mean32, rstd32 = (torch.empty(t.shape, dtype=torch.float32, device=x.device) for t in (mean_like, rstd_like))
    outs_like = (mean32, rstd32, mean_like, rstd_like)
    channels_last = x.dim() > 2 and x[0, 0].numel() > 1 and x.stride(1) == 1
    if channels_last:
        assert x[0].numel() // groups < 2**24
        states = [torch.empty(n, c, dtype=torch.float32, device=x.device) for _ in range(4)]
        channel = reduction_builder(CHANNEL_STATES, x, dims=tuple(range(2, x.dim())), outs_like=states, params=(eps,))
        group = reduction_builder(GROUP_STATS, *(grouped(s) for s in states), dims=(2,), outs_like=outs_like, params=(eps,))
    else:
        stats = reduction_builder(NORM_STATS, grouped(x), dims=tuple(range(2, x.dim() + 1)), outs_like=outs_like,
                                  params=(eps,))
    apply = elementwise_builder(normalize, grouped(x), per_group(mean32), per_group(rstd32), per_channel(w),
                                per_channel(b), out_like=grouped(y_like), common_dtype=torch.float32)

    def fn(x, w, b, *, out):
        y, mean, rstd = out
        if channels_last:
            channel(x, out=tuple(states))
            group(*(grouped(s) for s in states), out=(mean32, rstd32, mean, rstd))
        else:
            stats(grouped(x), out=(mean32, rstd32, mean, rstd))
        apply(grouped(x), per_group(mean32), per_group(rstd32), per_channel(w), per_channel(b), out=grouped(y))
        return out

    return fn


def batch_norm_fwd_builder(x: torch.Tensor, w: torch.Tensor, b: torch.Tensor, *, eps: float):
    """torch.native_batch_norm(x, w, b, None, None, True, momentum, eps): training, without
    running statistics. Returns fn(x, w, b, out=) for out = (y, mean, invstd), both float32 of
    shape (C,)."""
    c = x.shape[1]
    spatial = (1,) * (x.dim() - 2)

    def per_channel(t):
        return t.view(c, *spatial)

    y_like, mean_like, invstd_like = torch.native_batch_norm(x.to("meta"), w.to("meta"), b.to("meta"), None, None,
                                                             True, 0.1, eps)
    stats = reduction_builder(NORM_STATS, x, dims=(0, *range(2, x.dim())), outs_like=(mean_like, invstd_like),
                              params=(eps,))
    apply = elementwise_builder(normalize, x, per_channel(mean_like), per_channel(invstd_like), per_channel(w),
                                per_channel(b), out_like=y_like, common_dtype=torch.float32)

    def fn(x, w, b, *, out):
        y, mean, invstd = out
        stats(x, out=(mean, invstd))
        apply(x, per_channel(mean), per_channel(invstd), per_channel(w), per_channel(b), out=y)
        return out

    return fn
