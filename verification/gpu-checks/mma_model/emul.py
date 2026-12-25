"""Compare the GPU's mma.sync results bit for bit with MMA-Sim's model and some alternatives.

Exact integer arithmetic: every value is an integer times 2^-S. The model (the TensorLean fork's
`fusedDotAdd 25 .bf16`, ErrorBound/Numerics/TensorCore.lean): each product exact, its exponent the
sum of its factors' raw exponents (binade, or -126 for a subnormal); C's term likewise (f32's raw
exponent); zero terms dropped; every term cut toward zero to a multiple of 2^(emax - F); the sum
exact, then rounded toward zero to f32 (24 bits, emin -126); |sum| >= 2^128 is infinite.
"""
import array, sys, json
from multiprocessing import Pool

S = 400
INF = 'inf'

def dec_bf16(b):
    s = -1 if b >> 15 else 1
    E = (b >> 7) & 255; m = b & 127
    if E == 0:
        return s * (m << (S - 133)), -126
    return s * ((128 + m) << (S + E - 127 - 7)), E - 127

def dec_f32(b):
    s = -1 if b >> 31 else 1
    E = (b >> 23) & 255; m = b & 0x7FFFFF
    if E == 255:
        return (INF, s) if m == 0 else ('nan', 0)
    if E == 0:
        return s * (m << (S - 149)), -126
    return s * (((1 << 23) + m) << (S + E - 127 - 23)), E - 127

def ilog2(x):
    return abs(x).bit_length() - 1 - S

def trunc(x, sh):  # cut toward zero to a multiple of 2^sh (in the scaled units: 2^(sh+S))
    u = sh + S
    if u <= 0:
        return x
    q = abs(x) >> u << u
    return q if x >= 0 else -q

def round_f32(x, rn=False):
    if x == 0:
        return 0
    e = max(ilog2(x), -126)
    if rn:
        u = 1 << (e - 23 + S)
        a = abs(x); q, r = divmod(a, u)
        if 2 * r > u or (2 * r == u and q & 1):
            q += 1
        y = q * u
        if y >= 1 << (128 + S):
            return (INF, 1 if x > 0 else -1)
        return y if x > 0 else -y
    return trunc(x, e - 23)

def fda(c, ce, prods, F, rn=False, exp_true=False):
    """prods: list of (value, raw exponent). c: f32 value with its raw exponent."""
    terms = [(c, ce)] if c != 0 else []
    for v, e in prods:
        if v != 0:
            terms.append((v, ilog2(v) if exp_true else e))
    if not terms:
        return 0
    emax = max(e for _, e in terms)
    s = sum(trunc(v, emax - F) if F is not None else v for v, _ in terms)
    if abs(s) >= 1 << (128 + S):
        return (INF, 1 if s > 0 else -1)
    return round_f32(s, rn)

VARIANTS = ['model F25 RZ'] + [f'F{F} RZ' for F in (22, 23, 24, 26, 27, 28)] + \
    ['F25 RN', 'F25 RZ true-exp', 'F25 RZ chunks of 8', 'F25 RZ chunks of 4', 'exact RZ', 'exact RN']

def variant(name, c, ce, prods):
    if name == 'model F25 RZ':
        return fda(c, ce, prods, 25)
    if name.endswith(' RZ') and name.startswith('F') and ' ' not in name[:-3]:
        return fda(c, ce, prods, int(name[1:-3]))
    if name == 'F25 RN':
        return fda(c, ce, prods, 25, rn=True)
    if name == 'F25 RZ true-exp':
        return fda(c, ce, prods, 25, exp_true=True)
    if name.startswith('F25 RZ chunks of'):
        n = int(name.split()[-1]); acc, ae = c, ce
        for i in range(0, 16, n):
            acc = fda(acc, ae, prods[i:i + n], 25)
            if isinstance(acc, tuple):
                return acc
            ae = max(ilog2(acc), -126) if acc != 0 else -126
        return acc
    if name == 'exact RZ':
        return fda(c, ce, prods, None)
    if name == 'exact RN':
        return fda(c, ce, prods, None, rn=True)
    raise ValueError(name)

def check_mma(args):
    w, A, B, C, D = args
    a = [dec_bf16(x) for x in A]; b = [dec_bf16(x) for x in B]
    out = []
    for i in range(16):
        for j in range(8):
            prods = [(a[i * 16 + k][0] * b[j * 16 + k][0] >> S, a[i * 16 + k][1] + b[j * 16 + k][1]) for k in range(16)]
            c, ce = dec_f32(C[i * 8 + j])
            dg = dec_f32(D[i * 8 + j])
            got = dg if isinstance(dg[0], str) else dg[0]
            out.append([variant(v, c, ce, prods) == got for v in VARIANTS])
    return w, out

def main(d):
    A = array.array('H'); B = array.array('H'); C = array.array('I'); D = array.array('I')
    for arr, name in ((A, 'A'), (B, 'B'), (C, 'C'), (D, 'D')):
        with open(f'{d}/{name}.bin', 'rb') as f:
            arr.frombytes(f.read())
    cats = open(f'{d}/cats.txt').read().split()
    n = len(cats)
    jobs = [(w, A[w * 256:(w + 1) * 256], B[w * 128:(w + 1) * 128], C[w * 128:(w + 1) * 128], D[w * 128:(w + 1) * 128]) for w in range(n)]
    tally = {}
    first_miss = {}
    with Pool() as p:
        for w, out in p.imap_unordered(check_mma, jobs, chunksize=8):
            t = tally.setdefault(cats[w], [0] * (len(VARIANTS) + 1))
            for e, row in enumerate(out):
                t[-1] += 1
                for v, ok in enumerate(row):
                    t[v] += ok
                if not row[0] and cats[w] not in first_miss:
                    first_miss[cats[w]] = (w, e // 8, e % 8)
    res = {'variants': VARIANTS, 'tally': tally, 'first_model_miss': first_miss}
    print(json.dumps(res, indent=1))
    tot = [sum(t[v] for t in tally.values()) for v in range(len(VARIANTS) + 1)]
    print('ALL', {v: f'{tot[i]}/{tot[-1]}' for i, v in enumerate(VARIANTS)})
    return res

if __name__ == '__main__':
    main(sys.argv[1])
