"""The ceilings for compute-bound and memory-bound ops, and the reference microbenchmark.
Needs a GPU."""

import math

import pytest
import torch

from sol_eval.measure import ceiling_gbps, measure, peak_flops_per_sm_clock
from sol_eval.reference import reference

pytestmark = pytest.mark.skipif(not torch.cuda.is_available(), reason="needs a GPU")


def test_mma_rate_is_a_whole_tensor_core_rate():
    # Dense bf16 rates with a float32 accumulator, per SM per clock, are powers of two: 512
    # on GeForce sm_86 and sm_89, and on sm_120 by NVIDIA's ratings; 1024 on the workstation
    # cards of those chips; 2048 on A100. A loop that leaves the tensor cores idle part of the
    # time, or a clock read wrong, lands between them.
    rate, clocks = peak_flops_per_sm_clock()
    assert clocks.sm_mhz > 0
    assert abs(math.log2(rate) - round(math.log2(rate))) < math.log2(1.05), (rate, clocks.sm_mhz)


def test_copy_runs_below_the_memory_ceiling():
    # torch's copy reached 88% of the bus's rate on the RTX 5060 Ti. A wrong bus width, or a
    # memory clock that NVML reports in another unit, puts it above 1 or below one half.
    src = torch.empty(2**30, dtype=torch.uint8, device="cuda")
    us, clocks = measure(lambda x, *, out: out.copy_(x), (src,), torch.empty_like(src))
    share = 2 * src.nbytes / us / 1e3 / ceiling_gbps(clocks.mem_mhz)
    assert 0.5 < share < 1, (share, clocks.mem_mhz)


def test_reference_runs_the_tensor_cores_at_the_measured_rate():
    # FLOPs alone: the MMA warps must keep the tensor cores as busy as the ceiling's loop,
    # or the reference would be easy to beat
    rate, _ = peak_flops_per_sm_clock()
    ref = reference(5e11, 0, 0)
    sms = torch.cuda.get_device_properties(torch.cuda.current_device()).multi_processor_count
    ref_rate = ref["flops"] / (ref["us"] * 1e-6) / (sms * ref["sm_mhz"] * 1e6)
    assert ref_rate > 0.95 * rate, (ref_rate, rate)


def test_reference_streams_bytes_below_the_memory_ceiling():
    # bytes alone: as for the copy, a broken load/store loop lands below half the ceiling
    ref = reference(0, 2**29, 2**29)
    share = ref["bytes"] / ref["us"] / 1e3 / ceiling_gbps(ref["mem_mhz"])
    assert 0.5 < share < 1, (share, ref["mem_mhz"])
