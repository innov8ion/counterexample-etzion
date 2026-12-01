"""Shared GF(2) 4x4 helpers. Matrix = 16-bit int, bit 4i+j = entry (row i, col j)."""
I = 0x8421
def rows(M): return [(M >> (4 * i)) & 15 for i in range(4)]
def rank4(M):
    vs = rows(M); r = 0
    for bit in range(4):
        p = next((i for i in range(r, 4) if vs[i] >> bit & 1), None)
        if p is None: continue
        vs[r], vs[p] = vs[p], vs[r]
        for i in range(4):
            if i != r and vs[i] >> bit & 1: vs[i] ^= vs[r]
        r += 1
    return r
RANK = [rank4(M) for M in range(65536)]
def mm(A, B):
    ra, rb = rows(A), rows(B); o = 0
    for i in range(4):
        r = 0
        for k in range(4):
            if ra[i] >> k & 1: r ^= rb[k]
        o |= r << (4 * i)
    return o
def inverse(A):
    r = rows(A); e = [1 << i for i in range(4)]
    for col in range(4):
        p = next(i for i in range(col, 4) if r[i] >> col & 1)
        r[col], r[p] = r[p], r[col]; e[col], e[p] = e[p], e[col]
        for i in range(4):
            if i != col and r[i] >> col & 1: r[i] ^= r[col]; e[i] ^= e[col]
    return sum(e[i] << (4 * i) for i in range(4))
def span(basis):
    out = [0]
    for b in basis: out += [x ^ b for x in out]
    return out
REPS = {'field': [0x829f, 0x41de, 0x29f7, 0x1dea], 'II': [0x2ba7, 0x8421, 0xe395, 0x16fb],
        'III': [0x263e, 0x53b7, 0x8421, 0x3842]}
CANON_B = [0x125a, 0x125b, 0x125c, 0x125d, 0x1269]
