"""Correctness: a result passes if it equals torch's on every element (for ops that are one
correctly rounded step), or if, on every element, its error against the float64 reference
is at most K times torch's own error on that element. An op torch does not have is held to K
ulp of a scale the op gives. docs/eval-design.md says why."""

import torch

# K per error rule. "max_scaled" (softmax forward) measures small entries against the largest
# one; "relative" (elementwise ops) measures every entry against itself; "sum_scaled" (softmax
# backward) measures every entry against the larger of itself and the size of the sum it uses.
# "fixed" (KDA, which torch does not have) measures every entry against the larger of itself
# and the scale the op gives, and the bound is K itself rather than K times torch's error.
K = {"max_scaled": 4, "sum_scaled": 4, "relative": 2, "fixed": 6}
PIECE = 2**24  # elements compared at a time in compare


def error(x: torch.Tensor, ref: torch.Tensor, rule: str, sum_size: torch.Tensor | None = None) -> torch.Tensor:
    """Error of each element of x, in units of eps of x's dtype, over the elements where ref
    rounded to x's dtype is finite. For "sum_scaled", sum_size gives, per element, the size of
    the summed terms its value depends on; for "fixed", the scale itself."""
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
    if rule == "fixed":
        scale = torch.maximum(scale, sum_size[finite])
    scale = scale.clamp_min(floor)
    return (x.double()[finite] - r).abs() / (info.eps * scale)


def compare(y: torch.Tensor, t: torch.Tensor | None, ref: torch.Tensor, rule: str,
            sum_size: torch.Tensor | None = None) -> str | None:
    """None if y passes under the op's rule, else why it fails. t is torch's result on the
    same inputs, or None for an op torch does not have."""
    if t is None:
        if y.shape != ref.shape:
            return f"got {tuple(y.shape)}, the reference is {tuple(ref.shape)}"
    elif y.shape != t.shape or y.dtype != t.dtype:
        return f"got {tuple(y.shape)} {y.dtype}, torch gives {tuple(t.shape)} {t.dtype}"
    if rule == "exact":
        # Values, not bits: torch's CUDA maximum(+0, -0) may return either zero, so the sign
        # of zero is not compared, and NaN payloads are not either.
        same = y == t
        if y.is_floating_point():
            same |= y.isnan() & t.isnan()
        wrong = (~same).sum().item()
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
    # Where torch gives NaN or inf and the reference is finite, torch's error says nothing: the
    # bound there is K units. Where torch lacks the op, the bound is K units everywhere.
    # The elements go in flat pieces of PIECE, so that the float64 temporaries of a large
    # output fit beside the reference on an 8 GB card.
    flat = [None if x is None else x.reshape(-1) for x in (y, t, ref, sum_size)]
    bad_count, worst = 0, None
    for start in range(0, y.numel(), PIECE):
        yp, tp, rp, sp = [None if x is None else x[start:start + PIECE] for x in flat]
        e_y = error(yp, rp, rule, sp)
        e_t = error(tp, rp, rule, sp) if t is not None else torch.zeros_like(e_y)
        bound = K[rule] * e_t.nan_to_num(nan=1.0, posinf=1.0).clamp_min(1.0)
        bad = ~(e_y <= bound)  # also catches NaN
        if bad.any():
            bad_count += bad.sum().item()
            ratio = (e_y / bound).nan_to_num(float("inf"))
            i = ratio.argmax()
            if worst is None or ratio[i].item() > worst[0]:
                worst = (ratio[i].item(), e_y[i].item(), bound[i].item(), e_t[i].item())
    if bad_count:
        _, e, b, e_torch = worst
        torch_error = f" (torch {e_torch:.3g})" if t is not None else ""
        return f"{bad_count} elements over the bound; worst error {e:.3g} ulp, bound {b:.3g}{torch_error}"
    return None


def compare_outputs(y, t, ref, rule, sum_size) -> str | None:
    """compare for an op with one output, or for each of an op's tuple of outputs, with the
    same rule; KDA returns o and its final state."""
    if not isinstance(y, tuple):
        return compare(y, t, ref, rule, sum_size)
    for i in range(len(y)):
        failure = compare(y[i], None if t is None else t[i], ref[i], rule, None if sum_size is None else sum_size[i])
        if failure:
            return f"output {i}: {failure}"
    return None


def as_tuple(x):
    return x if isinstance(x, tuple) else (x,)


def references(op, inputs, options) -> tuple[tuple, tuple, tuple]:
    """torch's result, the float64 reference and the op's sum sizes for these inputs, each a
    tuple with one entry per output."""
    ref = as_tuple(op.ref64(*inputs, **options))
    t = (None,) * len(ref)  # torch lacks the op
    if op.torch_fn:
        out = op.make_out(*inputs, **options)
        op.torch_fn(*inputs, out=out, **options)
        t = as_tuple(out)
    sum_size = as_tuple(op.sum_size(*inputs, **options)) if op.sum_size else (None,) * len(ref)
    return t, ref, sum_size


def compare_all(op, y, references) -> str | None:
    """compare on every output, each under its own rule."""
    rules = op.rule if isinstance(op.rule, tuple) else (op.rule,)
    for i, (y, t, ref, rule, sum_size) in enumerate(zip(as_tuple(y), *references[:2], rules, references[2])):
        failure = compare(y, t, ref, rule, sum_size)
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
