"""Correctness: a result passes if it equals torch's on every element (for ops that are one
correctly rounded step), or if, on every element, its error against the float64 reference
is at most K times torch's own error on that element. docs/eval-design.md says why."""

import torch

# K per error rule. "max_scaled" (softmax forward) measures small entries against the largest
# one; "relative" (elementwise ops) measures every entry against itself; "sum_scaled" (softmax
# backward) measures every entry against the larger of itself and the size of the sum it uses.
K = {"max_scaled": 4, "sum_scaled": 4, "relative": 2}

# Rule 8 of docs/precision.md: the share of a 16-bit output's elements that may differ from
# torch, on outputs of at least MIN_ELEMENTS_FOR_SHARE elements. On the card a correct kernel
# differed on at most 0.018%, and a kernel that rounds every step to 16 bits on at least 11.3%.
MAX_DIFFERING = 0.01
MIN_ELEMENTS_FOR_SHARE = 256


def error(x: torch.Tensor, ref: torch.Tensor, rule: str, sum_size: torch.Tensor | None = None) -> torch.Tensor:
    """Error of each element of x, in units of eps of x's dtype, over the elements where ref
    rounded to x's dtype is finite. For "sum_scaled", sum_size gives, per element, the size of
    the summed terms its value depends on."""
    info = torch.finfo(x.dtype)
    finite = ref.to(x.dtype).isfinite()
    r = ref[finite]
    floor = info.tiny
    if rule == "max_scaled" and r.numel() > 0:
        floor = max(info.eps * r.abs().max().item(), info.tiny)
    scale = r.abs()
    if rule == "sum_scaled":
        # the sum may carry a float32 sum's rounding error, whatever x's dtype
        scale = torch.maximum(scale, torch.finfo(torch.float32).eps / info.eps * sum_size[finite])
    scale = scale.clamp_min(floor)
    return (x.double()[finite] - r).abs() / (info.eps * scale)


def bound(e_t: torch.Tensor, rule: str) -> torch.Tensor:
    """The largest error allowed on each element, given torch's. Where torch gives NaN or inf
    and the reference is finite, torch's error says nothing, and the bound is K units. The
    floor of one unit stands for torch's own error against the exact result, which a float32
    or float64 reference can miss."""
    return K[rule] * e_t.nan_to_num(nan=1.0, posinf=1.0).clamp_min(1.0)


def differing(y: torch.Tensor, t: torch.Tensor) -> int:
    """How many elements of y differ from torch's t, counting NaN as equal to NaN."""
    same = y == t
    if y.is_floating_point():
        same |= y.isnan() & t.isnan()
    return (~same).sum().item()


def compare(y: torch.Tensor, t: torch.Tensor, ref: torch.Tensor, rule: str,
            sum_size: torch.Tensor | None = None, max_differing: float | None = None) -> str | None:
    """None if y passes under the op's rule, else why it fails. t is torch's result on the
    same inputs. With max_differing, a bf16 or fp16 y of MIN_ELEMENTS_FOR_SHARE elements or
    more also fails if more than that share of its elements differ from torch's."""
    if y.shape != t.shape or y.dtype != t.dtype:
        return f"got {tuple(y.shape)} {y.dtype}, torch gives {tuple(t.shape)} {t.dtype}"
    if rule == "exact" or not y.is_floating_point():
        # An integer or bool result has one right answer, whatever the op's rule.
        # Values, not bits: torch's CUDA maximum(+0, -0) may return either zero, so the sign
        # of zero is not compared, and NaN payloads are not either.
        wrong = differing(y, t)
        return f"{wrong} of {y.numel()} elements differ from torch" if wrong else None
    # A reference too large for y's dtype rounds to inf, and y must be inf there too.
    # Measured as finite, it gave torch an infinite error and so an infinite bound.
    rounded = ref.to(y.dtype)
    special = ~rounded.isfinite()
    ys, rs = y[special].double(), rounded[special].double()
    nan = rs.isnan()
    if not torch.equal(ys.isnan(), nan) or not torch.equal(ys[~nan], rs[~nan]):
        return "does not match the reference where it is NaN or inf"
    # Each element against torch's error on the same element: one element where torch's
    # formula underflows must not loosen the bound on all the others.
    e_y, e_t = error(y, ref, rule, sum_size), error(t, ref, rule, sum_size)
    b = bound(e_t, rule)
    bad = ~(e_y <= b)  # also catches NaN
    if bad.any():
        i = (e_y / b).nan_to_num(float("inf")).argmax()
        return (f"{bad.sum().item()} elements over the bound; worst error {e_y[i].item():.3g} ulp, "
                f"bound {b[i].item():.3g} (torch {e_t[i].item():.3g})")
    if (max_differing is not None and y.dtype in (torch.bfloat16, torch.float16)
            and y.numel() >= MIN_ELEMENTS_FOR_SHARE):
        wrong = differing(y, t)
        if wrong > max_differing * y.numel():
            return (f"{wrong} of {y.numel()} elements ({100 * wrong / y.numel():.2g}%) differ from torch, "
                    f"more than {100 * max_differing:g}%")
    return None


def as_tuple(x):
    return x if isinstance(x, tuple) else (x,)


def references(op, inputs, options) -> tuple[tuple, tuple, tuple]:
    """torch's result, the float64 reference and the op's sum sizes for these inputs, each a
    tuple with one entry per output."""
    t = op.make_out(*inputs, **options)
    op.torch_fn(*inputs, out=t, **options)
    t = as_tuple(t)
    sum_size = as_tuple(op.sum_size(*inputs, **options)) if op.sum_size else (None,) * len(t)
    return t, as_tuple(op.ref64(*inputs, **options)), sum_size


def compare_all(op, y, references) -> str | None:
    """compare on every output, each under its own rule."""
    rules = op.rule if isinstance(op.rule, tuple) else (op.rule,)
    for i, (y, t, ref, rule, sum_size) in enumerate(zip(as_tuple(y), *references[:2], rules, references[2])):
        failure = compare(y, t, ref, rule, sum_size, op.max_differing)
        if failure:
            return f"output {i}: {failure}" if len(rules) > 1 else failure
    return None


def check(op, fn, inputs, options) -> str | None:
    """Run fn once on inputs and compare its outputs; None if it passes. options are the
    case's non-tensor arguments, which fn was built with."""
    y = op.make_out(*inputs, **options)
    fn(*inputs, out=y)
    return compare_all(op, y, references(op, inputs, options))


def poison(y: torch.Tensor, t: torch.Tensor):
    """Fill y with what no correct call writes where torch wrote t: NaN, or for an index or a
    bool the complement of torch's result."""
    if y.is_floating_point():
        y.fill_(float("nan"))
    else:
        y.copy_(~t)


def check_graph(op, g, copies, new_inputs, options) -> str | None:
    """Give every input copy new values at the same addresses, poison every output copy,
    replay the timed graph once, and compare every output copy. A call that did its work
    eagerly but not under the graph leaves the poison behind; one that returns a result cached
    from earlier inputs returns the wrong values."""
    refs = references(op, new_inputs, options)
    for x, y in copies:
        for a, b in zip(x, new_inputs):
            a.copy_(b)
        for a, t in zip(as_tuple(y), refs[0]):
            poison(a, t)
    g.replay()
    for _, y in copies:
        failure = compare_all(op, y, refs)
        if failure:
            return f"after a graph replay: {failure}"
    return None
