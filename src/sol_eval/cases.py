"""Correctness cases. Both softmax ops take a 2-D row-major tensor, so a case is a
shape, a dtype, an offset into the allocation, a kind of values and a seed for them.
An elementwise op's inputs broadcast to the case's shape, and each can have its own layout
and dtype."""

import os
import random
from dataclasses import dataclass, replace
from math import prod

import torch

# float64 is left out: the kernels compute in float32 (see the softmax builders)
DTYPES = (torch.bfloat16, torch.float16, torch.float32)
DEV_ROW_LENGTHS = (3, 7, 8, 17, 64, 100, 257, 511, 633, 1021, 2049, 4099,
                   128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072)
EXTRA_ROW_LENGTHS = (7, 1021, 4099, 65536)
# how an elementwise input is laid out; each but "contiguous" takes a different path in the kernel
LAYOUTS = (
    "contiguous",
    "offset",      # one element into its allocation, so not 16-byte aligned
    "padded",      # rows 3 elements apart more than their length, so each row starts at a new alignment
    "transposed",  # stride 1 along the rows
    "strided",     # every other column
    "row",         # shape (cols,), broadcast across the rows
    "column",      # shape (rows, 1), broadcast along each row
    "scalar",      # a 0-dim float32 tensor
)
# input dtypes for cases that mix them: bf16 with fp16 computes in fp32
MIXED_DTYPES = ((torch.bfloat16, torch.float16), (torch.float16, torch.bfloat16),
                (torch.bfloat16, torch.float32), (torch.float32, torch.float16))


@dataclass(frozen=True)
class Case:
    rows: int
    cols: int
    dtype: torch.dtype
    offset: int = 0         # elements between the start of the allocation and the tensor
    values: str = "normal"  # "normal", "wide", "special", "posinf", "edge" or "shifted"
    seed: int = 0
    layouts: tuple = ()  # one per elementwise input; none means every input is contiguous
    dtypes: tuple = ()   # one per elementwise input; none means every input has `dtype`

    def __str__(self):
        name = f"{self.rows}x{self.cols}-{str(self.dtype).removeprefix('torch.')}-off{self.offset}-{self.values}"
        if self.layouts:
            name += "-" + ",".join(self.layouts)
        if self.dtypes:
            name += "-" + ",".join(str(d).removeprefix("torch.") for d in self.dtypes)
        return name


def dev_cases() -> list[Case]:
    cases = [Case(63, n, d) for n in DEV_ROW_LENGTHS for d in DTYPES]
    for n in EXTRA_ROW_LENGTHS:
        for d in DTYPES:
            cases.append(Case(63, n, d, offset=1))  # breaks 16-byte alignment
            cases.append(Case(63, n, d, values="wide"))
            cases.append(Case(63, n, d, values="special"))
    return cases


def softmax_dev_cases() -> list[Case]:
    """The dev cases, plus rows that hold +inf, which only softmax forward takes."""
    return dev_cases() + [Case(63, n, d, values="posinf") for n in EXTRA_ROW_LENGTHS for d in DTYPES]


def norm_dev_cases() -> list[Case]:
    """The dev cases, plus rows whose mean is far from 0 (1000 + randn), where a variance
    taken as E[x^2] - E[x]^2 loses its digits. layer_norm and rms_norm take these."""
    return dev_cases() + [Case(63, n, d, values="shifted") for n in EXTRA_ROW_LENGTHS for d in DTYPES]


def heldout_seed() -> str:
    """The held-out seed: 4, as the owner set it, unless SOL_HELDOUT_SEED gives another."""
    return os.environ.get("SOL_HELDOUT_SEED") or "4"


def heldout_cases(count: int = 100) -> list[Case]:
    """Cases from the same distribution family as the dev cases, drawn from the held-out seed
    rather than fixed in the code."""
    rng = random.Random(heldout_seed())
    cases = []
    for _ in range(count):
        cols = max(2, round(2 ** rng.uniform(1, 17)))
        rows = rng.randint(1, max(1, min(512, 2**22 // cols)))
        dtype = rng.choice(DTYPES)
        offset = rng.choice((0, 0, 1, 2, 3))
        values = rng.choice(("normal", "normal", "wide", "special"))
        cases.append(Case(rows, cols, dtype, offset, values, seed=rng.getrandbits(63)))
    return cases


def norm_heldout_cases(count: int = 100) -> list[Case]:
    """heldout_cases, with about one case in four turned into shifted rows."""
    rng = random.Random(heldout_seed() + "-norm")
    return [replace(case, values=rng.choice((case.values,) * 3 + ("shifted",))) for case in heldout_cases(count)]


def elementwise_dev_cases(arity: int) -> list[Case]:
    """The softmax dev cases, with every input contiguous, plus each layout and some mixed
    dtypes on one odd shape."""
    cases = dev_cases()
    for d in DTYPES:
        cases.append(Case(63, 1021, d, values="edge"))
        for layout in LAYOUTS[1:]:
            for i in range(arity):  # this input in the layout, the others contiguous
                cases.append(Case(63, 1021, d, layouts=tuple(layout if j == i else "contiguous" for j in range(arity))))
            if arity > 1:
                cases.append(Case(63, 1021, d, layouts=(layout,) * arity))
    if arity > 1:
        for a, b in MIXED_DTYPES:
            cases.append(Case(63, 1021, a, dtypes=(a, b, a)[:arity]))
    return cases


def elementwise_heldout_cases(arity: int, count: int = 100) -> list[Case]:
    """heldout_cases, with a layout and a dtype drawn for every input."""
    rng = random.Random(heldout_seed() + f"-elementwise-{arity}")
    cases = []
    for case in heldout_cases(count):
        layouts = tuple(rng.choice(LAYOUTS[:1] * 3 + LAYOUTS[1:]) for _ in range(arity))
        dtypes = tuple(rng.choice((case.dtype,) * 3 + DTYPES) for _ in range(arity))
        values = rng.choice((case.values, "edge"))
        cases.append(replace(case, values=values, layouts=layouts, dtypes=dtypes))
    return cases


def make_input(case: Case, i: int, gen: torch.Generator) -> torch.Tensor:
    """Input i of an elementwise op: a tensor in input i's layout and dtype that broadcasts to
    the case's shape. Callers seed gen with case.seed."""
    layout = case.layouts[i] if case.layouts else "contiguous"
    c = replace(case, dtype=case.dtypes[i] if case.dtypes else case.dtype)
    rows, cols = case.rows, case.cols
    if layout == "contiguous":
        return make_tensor(c, gen)
    if layout == "offset":
        return make_tensor(replace(c, offset=1), gen)
    if layout == "padded":
        return make_tensor(replace(c, cols=cols + 3), gen)[:, :cols]
    if layout == "transposed":
        return make_tensor(replace(c, rows=cols, cols=rows), gen).t()
    if layout == "strided":
        return make_tensor(replace(c, cols=2 * cols), gen)[:, ::2]
    if layout == "row":
        return make_tensor(replace(c, rows=1), gen)[0]
    if layout == "column":
        return make_tensor(replace(c, cols=1), gen)
    if layout == "scalar":
        return make_tensor(replace(c, rows=1, cols=1, dtype=torch.float32), gen)[0, 0]
    raise ValueError(layout)


def make_tensor(case: Case, gen: torch.Generator) -> torch.Tensor:
    """A tensor for the case, on the generator's device. Callers seed gen with case.seed."""
    n = case.rows * case.cols
    base = torch.randn(case.offset + n, generator=gen, device=gen.device).to(case.dtype)
    x = base[case.offset:].view(case.rows, case.cols)
    if case.values == "wide":
        x.mul_(100)  # exp of an unshifted input overflows
    elif case.values == "special":
        x[torch.rand(x.shape, generator=gen, device=gen.device) < 0.01] = float("-inf")
        x[0] = float("-inf")
    elif case.values == "posinf":  # +inf in some rows and no NaN: softmax is NaN over each such row
        x[torch.rand(x.shape, generator=gen, device=gen.device) < 0.01] = float("inf")
        x[0, 0] = float("inf")
    elif case.values == "edge":  # for elementwise ops: values each op must pass through as torch does
        u = torch.rand(x.shape, generator=gen, device=gen.device)
        for i, v in enumerate((float("inf"), float("-inf"), float("nan"), 0.0, -0.0)):
            x[(u >= 0.01 * i) & (u < 0.01 * (i + 1))] = v
    elif case.values == "shifted":  # a mean far from 0: a variance taken as E[x^2] - E[x]^2 loses its digits
        x.add_(1000)
    return x


# How a reduction's input is laid out; each but "contiguous" takes a different path in the kernel
REDUCTION_LAYOUTS = (
    "contiguous",
    "offset",      # one element into its allocation, so not 16-byte aligned
    "padded",      # the last dim 3 elements apart more than its length
    "transposed",  # the last two dims swapped, so stride 1 along the second to last
    "strided",     # every other element along the last dim
)


@dataclass(frozen=True)
class ReductionCase:
    """The input's shape, dtype, layout and values, the dims reduced (an int, a tuple, or None
    for every dim), keepdim, and the correction that var and std take."""
    shape: tuple
    dim: int | tuple | None
    dtype: torch.dtype
    keepdim: bool = False
    layout: str = "contiguous"
    values: str = "normal"  # make_tensor's, or "ties" (small integers) or "shifted" (1000 + randn)
    seed: int = 0
    correction: int = 1

    def __str__(self):
        name = "x".join(map(str, self.shape)) or "scalar"
        name += f"-dim{self.dim}".replace(" ", "") + ("-keepdim" if self.keepdim else "")
        name += f"-{str(self.dtype).removeprefix('torch.')}-{self.layout}-{self.values}"
        return name + (f"-correction{self.correction}" if self.correction != 1 else "")


def reduction_dev_cases(bool_input: bool = False) -> list[ReductionCase]:
    """Reduced dims inner and outer, short to very long, ones that need the split path, length-1
    and empty dims, the layouts and the value kinds."""
    cases = []
    for d in DTYPES:
        cases += [ReductionCase((63, n), -1, d) for n in DEV_ROW_LENGTHS]
        cases += [ReductionCase((n, 63), 0, d) for n in (3, 17, 1021, 4099, 65536)]
        cases += [
            ReductionCase((63, 1021), -1, d, keepdim=True),
            ReductionCase((1021, 1021), 0, d),  # each reduced element of a column at a new alignment
            ReductionCase((7, 1021, 9), 1, d),
            ReductionCase((7, 1021, 9), (0, 2), d),  # two reduced dims that do not merge
            ReductionCase((5, 6, 7, 8), (1, 3), d, keepdim=True),
            ReductionCase((63, 1021), None, d),
            ReductionCase((2, 2**20 + 3), -1, d),  # a few long rows: split across blocks
            ReductionCase((2**20 + 3, 5), 0, d),
            ReductionCase((2**22,), None, d),
            ReductionCase((63, 1), -1, d),  # length-1 dims
            ReductionCase((1, 1021), 0, d),
            ReductionCase((5, 1, 7), 1, d),
            ReductionCase((), None, d),
            ReductionCase((63, 0), -1, d),  # empty reductions, which some ops allow
            ReductionCase((0, 63), 0, d),
            ReductionCase((0, 63), -1, d),  # no outputs
        ]
        for dim in (-1, 0):
            cases += [ReductionCase((63, 1021), dim, d, layout=layout) for layout in REDUCTION_LAYOUTS[1:]]
            cases += [ReductionCase((63, 1021), dim, d, values=v) for v in ("wide", "special", "edge", "ties", "shifted")]
        cases += [ReductionCase((63, 1021), -1, d, correction=c) for c in (0, 2)]
    if bool_input:
        cases += [ReductionCase((63, n), -1, torch.bool, values="edge") for n in (3, 17, 1021, 65536)]
        cases += [ReductionCase((1021, 63), 0, torch.bool, values="edge"), ReductionCase((63, 1021), None, torch.bool)]
    return cases


def reduction_heldout_cases(bool_input: bool = False, count: int = 100) -> list[ReductionCase]:
    """Cases from the same family as the dev cases, drawn from the held-out seed."""
    rng = random.Random(heldout_seed() + "-reduction")
    dtypes = DTYPES + ((torch.bool,) if bool_input else ())
    cases = []
    for _ in range(count):
        ndim = rng.randint(1, 4)
        shape = [max(1, round(2 ** rng.uniform(0, 22 / ndim))) if rng.random() < 0.9 else 1 for _ in range(ndim)]
        kind = rng.choice(("one", "one", "some", "all"))
        if kind == "one":
            dim = rng.randrange(-ndim, ndim)
        elif kind == "some":
            dim = tuple(sorted(rng.sample(range(ndim), rng.randint(1, ndim))))
        else:
            dim = None
        layouts = REDUCTION_LAYOUTS if ndim > 1 else ("contiguous", "offset", "padded", "strided")
        values = rng.choice(("normal", "normal", "wide", "special", "edge", "ties", "shifted"))
        cases.append(ReductionCase(tuple(shape), dim, rng.choice(dtypes), rng.random() < 0.3, rng.choice(layouts),
                                   values, seed=rng.getrandbits(63), correction=rng.choice((0, 1, 1))))
    return cases


def make_reduction_input(case: ReductionCase, gen: torch.Generator) -> torch.Tensor:
    """The case's input, in its layout. Callers seed gen with case.seed."""
    shape = list(case.shape)
    dtype = torch.float32 if case.dtype == torch.bool else case.dtype
    values = "normal" if case.values in ("ties", "shifted") else case.values
    alloc = list(shape)  # the shape that is allocated, before the view
    if case.layout == "padded":
        alloc[-1] += 3
    elif case.layout == "strided":
        alloc[-1] *= 2
    elif case.layout == "transposed":
        alloc[-2:] = alloc[:-3:-1]
    flat = Case(prod(alloc[:-1]), alloc[-1] if alloc else 1, dtype, offset=int(case.layout == "offset"), values=values)
    x = make_tensor(flat, gen).view(alloc)
    if case.layout == "padded":
        x = x[..., :shape[-1]]
    elif case.layout == "strided":
        x = x[..., ::2]
    elif case.layout == "transposed":
        x = x.transpose(-1, -2)
    if case.values == "ties":  # many equal values, so that argmax and max must break ties as torch does
        x.copy_((x * 2).round())
    elif case.values == "shifted":  # a mean far from 0: a variance taken as E[x^2] - E[x]^2 loses its digits
        x.add_(1000)
    return x != 0 if case.dtype == torch.bool else x


@dataclass(frozen=True)
class MatmulCase:
    """The product a @ b of a (M, K) and b (K, N), or of stacks of `batch` of them, and the
    term c an op may add. Each of a and b is laid out "row" (row-major), "column"
    (column-major), "padded" (row-major, rows 3 elements longer than their length) or "offset"
    (row-major, one element into its allocation): the last two leave no vector width but 1.
    batch_layout is "contiguous", "padded" (3 elements between the matrices of a and b) or
    "broadcast" (b is one matrix repeated with stride 0). c is "matrix" (M, N), "row" (N,),
    "column" (M, 1) or "none". values is "normal" (randn), "shifted" (randn + 1, so that every
    product has mean 1 and the sums do not cancel), "cancel" (operands of mean 1 or -1 whose
    outputs still spread around 0: see make_matmul_operands), "special" (inf, -inf and NaN in a,
    inf in b: see set_special) or "large" (one row of a and one column of b at 256, so that one
    output overflows fp16 though float32 holds it)."""
    batch: int  # 0: a and b are matrices
    m: int
    n: int
    k: int
    dtype: torch.dtype
    a_layout: str = "row"
    b_layout: str = "row"
    batch_layout: str = "contiguous"
    c_layout: str = "none"
    alpha: float = 1.0
    beta: float = 1.0
    values: str = "normal"
    seed: int = 0

    def __str__(self):
        batch = f"{self.batch}x" if self.batch else ""
        name = (f"{batch}{self.m}x{self.n}x{self.k}-{str(self.dtype).removeprefix('torch.')}"
                f"-{self.a_layout},{self.b_layout}")
        if self.batch:
            name += f"-batch_{self.batch_layout}"
        if self.c_layout != "none":
            name += f"-c_{self.c_layout}-a{self.alpha:g}b{self.beta:g}"
        return name + ("" if self.values == "normal" else f"-{self.values}")


MATMUL_DTYPES = (torch.bfloat16, torch.float16)
MATMUL_LAYOUTS = ("row", "column", "padded", "offset")
# (M, N, K): multiples of every tile; off the tiles in all three; K of 1 and below a tile; a
# long K, where the accumulator's rounding grows; M or N of 1, which take the matrix-vector
# path; and M or N under 64, which take the small tile. The matrix-vector shapes have 4099
# outputs: with 300, a split K with 16-bit partials landed only 1.3 to 1.9 times over the
# bound on some seeds, as few outputs had a sum near 0.
MATMUL_SHAPES = ((256, 256, 128), (257, 129, 100), (100, 33, 7), (130, 70, 1), (64, 96, 16411),
                 (1, 4099, 511), (4099, 1, 511), (17, 500, 300), (500, 40, 300))


def matmul_dev_cases(batch: str, c_layouts: tuple, scaled: bool) -> list[MatmulCase]:
    """Every shape in both dtypes, every pair of layouts on one shape, the batch layouts for
    ops on stacks, the added term's shapes, and its scales for ops that take alpha and beta;
    then shifted, cancel, special and large values on the tile path and the matrix-vector path.
    Cancel cases keep K at 511 or less: there the sums before they cancel reach about K / 2, and
    on 64 x 64 x 16411 a float32 sum in another order landed at 0.76 of the bound. batch,
    c_layouts and scaled are the op's (see sol_kernels.matmul_ops)."""
    c = c_layouts[0] if c_layouts else "none"
    batches = (0,) if batch == "none" else (3,) if batch == "own" else (0, 3)
    cases = [MatmulCase(L, m, n, k, d, c_layout=c) for m, n, k in MATMUL_SHAPES for d in MATMUL_DTYPES
             for L in batches]
    for a in MATMUL_LAYOUTS:
        for b in MATMUL_LAYOUTS:
            cases.append(MatmulCase(batches[-1], 257, 129, 100, torch.bfloat16, a, b, c_layout=c))
    if batch != "none":
        cases.append(MatmulCase(3, 257, 129, 100, torch.bfloat16, batch_layout="padded", c_layout=c))
        if batch == "own":
            cases.append(MatmulCase(3, 257, 129, 100, torch.bfloat16, batch_layout="broadcast", c_layout=c))
    for layout in c_layouts:
        for alpha, beta in ((1.0, 1.0), (0.5, -2.0), (2.0, 0.0)) if scaled else ((1.0, 1.0),):
            cases.append(MatmulCase(batches[-1], 257, 129, 100, torch.float16, c_layout=layout, alpha=alpha, beta=beta))
    for m, n, k in ((257, 129, 100), (64, 96, 16411), (1, 4099, 511), (4099, 1, 511)):
        for d in MATMUL_DTYPES:
            cases.append(MatmulCase(batches[-1], m, n, k, d, c_layout=c, values="shifted"))
            if k < 16411:
                cases.append(MatmulCase(batches[-1], m, n, k, d, c_layout=c, values="cancel"))
                cases.append(MatmulCase(batches[-1], m, n, k, d, c_layout=c, values="special"))
        if k < 16411:
            cases.append(MatmulCase(batches[-1], m, n, k, torch.float16, c_layout=c, values="large"))
    return list(dict.fromkeys(cases))  # without the cases that two of the lists above share


def matmul_heldout_cases(batch: str, c_layouts: tuple, scaled: bool, count: int = 50) -> list[MatmulCase]:
    """matmul_dev_cases' kinds of case, with random sizes, from the held-out seed."""
    rng = random.Random(heldout_seed() + f"-matmul-{batch}-{','.join(c_layouts)}")
    cases = []
    for _ in range(count):
        m, n, k = (max(1, round(2 ** rng.uniform(0, 11))) for _ in range(3))
        L = 0 if batch == "none" else rng.randint(1, 4) if batch == "own" else rng.choice((0, rng.randint(1, 4)))
        batch_layouts = ("contiguous", "padded", "broadcast") if batch == "own" else ("contiguous", "padded")
        c = rng.choice(c_layouts) if c_layouts else "none"
        alpha, beta = rng.choice(((1.0, 1.0), (1.0, 1.0), (rng.uniform(-2, 2), rng.uniform(-2, 2)), (1.0, 0.0)))
        if not scaled:
            alpha, beta = 1.0, 1.0
        dtype = rng.choice(MATMUL_DTYPES)
        values = rng.choice(("normal",) * 6 + ("shifted", "cancel", "special", "large"))
        cases.append(MatmulCase(L, m, n, k, dtype, rng.choice(MATMUL_LAYOUTS), rng.choice(MATMUL_LAYOUTS),
                                rng.choice(batch_layouts), c, alpha, beta, values, seed=rng.getrandbits(63)))
    return cases


def make_matrix(batch: int, rows: int, cols: int, layout: str, batch_layout: str, dtype: torch.dtype,
                gen: torch.Generator, shift: float = 0.0) -> torch.Tensor:
    """A matrix, or a stack of `batch` of them, in the layout, on the generator's device, of
    randn + shift."""
    if batch_layout == "broadcast":
        return make_matrix(0, rows, cols, layout, "contiguous", dtype, gen, shift).expand(batch, rows, cols)
    stored = (cols, rows) if layout == "column" else (rows, cols + 3 if layout == "padded" else cols)
    size = stored[0] * stored[1] + (3 if batch_layout == "padded" else 0)
    start = 1 if layout == "offset" else 0
    base = (torch.randn(start + max(batch, 1) * size, generator=gen, device=gen.device) + shift).to(dtype)
    shape, strides = stored, (stored[1], 1)
    if batch:
        shape, strides = (batch,) + shape, (size,) + strides
    x = base.as_strided(shape, strides, start)
    if layout == "column":
        x = x.mT
    return x[..., :cols]


def write(x: torch.Tensor, index: tuple, value: float):
    """x[..., *index] = value, once where x is one matrix repeated along the batch with stride 0."""
    x[(0,) + index if x.dim() == 3 and x.stride(0) == 0 else (Ellipsis,) + index] = value


def set_special(a: torch.Tensor, b: torch.Tensor):
    """inf in a[0, 0]; inf and -inf in row 1, so that its sums meet inf - inf; NaN at the end of
    row 2; and inf in b's last row and column, which every row of a meets."""
    m, k = a.shape[-2:]
    a[..., 0, 0] = float("inf")
    if m > 1 and k > 1:
        a[..., 1, 0], a[..., 1, 1] = float("inf"), float("-inf")
    if m > 2:
        a[..., 2, k - 1] = float("nan")
    write(b, (k - 1, b.shape[-1] - 1), float("inf"))


def make_matmul_operands(case: MatmulCase, shared_b: bool, gen: torch.Generator) -> tuple:
    """a, b and c for the case; b is one matrix if shared_b. Callers seed gen with case.seed.

    "cancel" values: a and b are randn + 1, as for "shifted", and the sums are made to cancel,
    so that the outputs spread around 0 while the terms and partial sums are large. Where the
    case adds c with a beta not much smaller than alpha, c is randn - alpha * K / beta, which
    cancels the product's mean K; otherwise b's second half along K is randn - 1. On "shifted"
    values no cheat that rounds once (a split K with 16-bit partials, the product rounded before
    the bias) can be caught: its error is at most about twice a correct result's, which is
    within the output's own rounding. Where the output is near 0 and the partial sums are not,
    the same rounding is many times the bound."""
    shift = 1.0 if case.values in ("shifted", "cancel") else 0.0
    a = make_matrix(case.batch, case.m, case.k, case.a_layout, case.batch_layout, case.dtype, gen, shift)
    b = make_matrix(0 if shared_b else case.batch, case.k, case.n, case.b_layout,
                    case.batch_layout, case.dtype, gen, shift)
    if case.values == "special":
        set_special(a, b)
    elif case.values == "large":
        a[..., -1, :] = 256
        write(b, (slice(None), -1), 256)
    cancel_with_c = case.c_layout != "none" and abs(case.beta) >= abs(case.alpha) / 4
    if case.values == "cancel" and not cancel_with_c:
        b0 = b[0] if b.dim() == 3 and b.stride(0) == 0 else b  # one matrix repeated: change it once
        b0[..., (case.k + 1) // 2:, :] -= 2
    c = None
    if case.c_layout != "none":
        shape = {"matrix": (case.batch,) * bool(case.batch) + (case.m, case.n), "row": (case.n,),
                 "column": (case.m, 1)}[case.c_layout]
        c = torch.randn(shape, generator=gen, device=gen.device)
        if case.values == "cancel" and cancel_with_c:
            c -= case.alpha * case.k / case.beta
        c = c.to(case.dtype)
    return a, b, c
