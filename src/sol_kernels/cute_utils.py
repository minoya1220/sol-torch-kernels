from collections.abc import Callable

import cutlass
import cutlass.cute as cute
from cutlass import Float32, Int32
from cutlass._mlir.dialects import llvm
from cutlass.cutlass_dsl import T, dsl_user_op


def warp_reduction_partial(value: cute.typing.Numeric, op: Callable, width: int) -> cute.typing.Numeric:
    """Reduce `value` across groups of `width` adjacent lanes with butterfly shuffles."""
    assert 1 <= width <= 32, f"width must be in [1,32], got {width}"
    assert (width & (width - 1)) == 0, f"width must be a power of 2, got {width}"
    result = value
    for i in range(width.bit_length() - 1):
        result = op(result, cute.arch.shuffle_sync_bfly(result, 1 << i))
    return result


def pointer_alignment(*tensors) -> int:
    """Largest power of two, up to 16 bytes, that divides the address of every tensor."""
    align = 16
    for t in tensors:
        while t.data_ptr() % align:
            align //= 2
    return align


@dsl_user_op
def trap(*, loc=None, ip=None):
    """Abort the kernel, as a failed device assert does in torch's CUDA kernels."""
    llvm.inline_asm(res=None, operands_=[], asm_string="trap;", constraints="", has_side_effects=True,
                    asm_dialect=llvm.AsmDialect.AD_ATT, loc=loc, ip=ip)


@dsl_user_op
def bits_of(x, *, loc=None, ip=None):
    """A Float32's bits as an Int32."""
    return Int32(llvm.bitcast(T.i32(), Float32(x).ir_value(loc=loc, ip=ip), loc=loc, ip=ip))


@dsl_user_op
def float_of(x, *, loc=None, ip=None):
    """The Float32 whose bits an Int32 holds."""
    return Float32(llvm.bitcast(T.f32(), Int32(x).ir_value(loc=loc, ip=ip), loc=loc, ip=ip))


@cute.jit
def atomic_apply(p: cute.Pointer, v: Float32, f: cutlass.Constexpr):
    """Atomically replace the Float32 at p with f(it, v), by compare-and-swap of its bits."""
    bits = cute.recast_ptr(p, dtype=Int32)
    old = cute.make_tensor(bits, cute.make_layout(1))[0]
    pending = Int32(1)
    while pending != 0:
        prev = cute.arch.atomic_cas(bits, cmp=old, val=bits_of(f(float_of(old), v)))
        pending = Int32(cutlass.select_(prev == old, Int32(0), Int32(1)))
        old = prev
