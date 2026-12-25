"""Deterministic test inputs for the mma check (seed 4). Pure Python; writes raw little-endian files."""
import random, struct, array

def bf16(sign, e, m):
    """bf16 bits for (-1)^sign * (1 + m/128) * 2^e (normal), or subnormal when e < -126 (m ignored then)."""
    if e < -126:  # subnormal: value = k * 2^-133, k in 1..127
        k = max(1, min(127, int(2.0 ** (e + 133))))
        return (sign << 15) | k
    return (sign << 15) | ((e + 127) << 7) | (m & 127)

def rnd(r, emin, emax):
    return bf16(r.getrandbits(1), r.randint(emin, emax), r.getrandbits(7))

def f32bits(x):
    return struct.unpack('<I', struct.pack('<f', x))[0]

def make(n_per=384, seed=4):
    r = random.Random(seed)
    cats = []  # (name, A[256], B[128], C[128] as f32 bits)
    def add(name, A, B, C=None):
        cats.append((name, A, B, C or [0] * 128))
    for _ in range(n_per):  # exact: small integers, sums exact in f32
        A = [struct.unpack('<I', struct.pack('<f', float(r.randint(-8, 8))))[0] >> 16 for _ in range(256)]
        B = [struct.unpack('<I', struct.pack('<f', float(r.randint(-8, 8))))[0] >> 16 for _ in range(128)]
        add('exact', A, B)
    for _ in range(n_per):  # normal: N(0,1) rounded to bf16 by truncation of f32 bits
        A = [f32bits(r.gauss(0, 1)) >> 16 for _ in range(256)]
        B = [f32bits(r.gauss(0, 1)) >> 16 for _ in range(128)]
        add('normal', A, B)
    for _ in range(n_per):  # spread: exponents over +-20
        add('spread', [rnd(r, -20, 20) for _ in range(256)], [rnd(r, -20, 20) for _ in range(128)])
    for _ in range(n_per):  # cutoff: one big A per row, the rest 15..35 binades lower
        A = []
        for row in range(16):
            kb = r.randrange(16)
            A += [rnd(r, 10, 10) if k == kb else rnd(r, -25, -5) for k in range(16)]
        add('cutoff', A, [rnd(r, -2, 2) for _ in range(128)])
    for _ in range(n_per):  # cancel: products at k0 and k1 cancel exactly, the rest far smaller
        k0, k1 = r.sample(range(16), 2)
        A = []
        for row in range(16):
            rowv = [rnd(r, -40, -15) for _ in range(16)]
            big = rnd(r, 8, 12)
            rowv[k0] = big; rowv[k1] = big ^ 0x8000
            A += rowv
        B = []
        for col in range(8):
            colv = [rnd(r, -3, 3) for _ in range(16)]
            colv[k1] = colv[k0]
            B += colv
        add('cancel', A, B)
    for _ in range(n_per):  # halves: big terms only in k<8 (or only in k>=8), small ones in the other half
        lo_big = r.getrandbits(1)
        A = []
        for row in range(16):
            A += [rnd(r, 5, 8) if ((k < 8) == bool(lo_big)) else rnd(r, -24, -14) for k in range(16)]
        add('halves', A, [rnd(r, -2, 2) for _ in range(128)])
    for _ in range(n_per):  # tiny: products near and below f32's normal range, subnormal inputs too
        add('tiny', [rnd(r, -135, -60) for _ in range(256)], [rnd(r, -135, -60) for _ in range(128)])
    for _ in range(n_per // 4):  # big: products near 2^127, some overflow
        add('big', [rnd(r, 58, 64) for _ in range(256)], [rnd(r, 58, 64) for _ in range(128)])
    for _ in range(n_per):  # accum: spread inputs with a nonzero f32 C
        C = [f32bits(r.choice([1, -1]) * r.random() * 2.0 ** r.randint(-30, 30)) for _ in range(128)]
        add('accum', [rnd(r, -20, 20) for _ in range(256)], [rnd(r, -20, 20) for _ in range(128)], C)
    for _ in range(n_per):  # tiny2: products around 2^-180 to 2^-125, the alignment floor's range
        add('tiny2', [rnd(r, -133, -62) for _ in range(256)], [rnd(r, -75, -62) for _ in range(128)])
    for _ in range(n_per):  # tinyacc: tiny products with a tiny f32 C (normal or subnormal)
        C = [f32bits(r.choice([1, -1]) * r.random() * 2.0 ** r.randint(-149, -110)) for _ in range(128)]
        add('tinyacc', [rnd(r, -133, -62) for _ in range(256)], [rnd(r, -75, -62) for _ in range(128)], C)
    return cats

def write(cats, d):
    A = array.array('H'); B = array.array('H'); C = array.array('I')
    for _, a, b, c in cats:
        A.extend(a); B.extend(b); C.extend(c)
    for name, arr in (('A', A), ('B', B), ('C', C)):
        with open(f'{d}/{name}.bin', 'wb') as f:
            arr.tofile(f)
    with open(f'{d}/cats.txt', 'w') as f:
        f.write('\n'.join(c[0] for c in cats) + '\n')

if __name__ == '__main__':
    import sys
    write(make(), sys.argv[1])
