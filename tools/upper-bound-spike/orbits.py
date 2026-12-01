# Left-right automorphisms (A,B) of the field-class MRD code U (A U B = U) and the orbits of the
# 70 surviving kernels K under K -> A K B. For each kernel, emit (A, B) mapping it to the orbit
# representative with the smallest refutation certificate.
import json, sys
exec(open(sys.argv[1]).read().split("REPS={")[0])
proto, certs, out = json.load(open(sys.argv[2]))['field'], json.load(open(sys.argv[3])), sys.argv[4]
I = 0x8421
def mm(A, B):
    ra, rb = rows(A), rows(B); o = 0
    for i in range(4):
        r = 0
        for k in range(4):
            if ra[i] >> k & 1: r ^= rb[k]
        o |= r << (4 * i)
    return o
def tr(A): return sum(((A >> (4*i+j)) & 1) << (4*j+i) for i in range(4) for j in range(4))
Sb = [0x829f, 0x41de, 0x29f7, 0x1dea]; S = set(span(Sb))
INV = [M for M in range(65536) if RANK[M] == 4]
def inverse(A):
    # Gauss-Jordan on [A | I] with 4-bit rows
    r = rows(A); e = [1 << i for i in range(4)]
    for col in range(4):
        p = next(i for i in range(col, 4) if r[i] >> col & 1)
        r[col], r[p] = r[p], r[col]; e[col], e[p] = e[p], e[col]
        for i in range(4):
            if i != col and r[i] >> col & 1: r[i] ^= r[col]; e[i] ^= e[col]
    return sum(e[i] << (4 * i) for i in range(4))
inv_of = {A: inverse(A) for A in INV}
assert all(mm(A, inv_of[A]) == I for A in INV)
# (A,B) preserves U = S^perp  iff  A^T S B^T = S.  Write a = A^T, b = B^T: a S b = S.
# Fix s1 = Sb[0] (invertible): a s1 b = s0 for some nonzero s0 in S, so b = s1^-1 a^-1 s0.
aut = []
s1i = inv_of[Sb[0]]
for a in INV:
    ai = inv_of[a]
    for s0 in S:
        if s0 == 0: continue
        b = mm(s1i, mm(ai, s0))
        if all(mm(mm(a, s), b) in S for s in Sb): aut.append((tr(a), tr(b)))
print('|Aut_LR(U_field)| =', len(aut))
Ub = proto['Ub']
def mat(c):
    M = 0
    for k in range(12):
        if c >> k & 1: M ^= Ub[k]
    return M
coord = {mat(c): c for c in range(4096)}
def kernel_set(p, q): return frozenset(mat(c) for c in range(4096) if dot(p, c) == 0 and dot(q, c) == 0)
kers = [kernel_set(c['p'], c['q']) for c in certs]
index = {k: i for i, k in enumerate(kers)}
orbit_of = [None] * len(kers); orbits = []
for i, K in enumerate(kers):
    if orbit_of[i] is not None: continue
    members = {}
    for (A, B) in aut:
        img = frozenset(mm(mm(A, M), B) for M in K)
        j = index[img]
        if j not in members: members[j] = (A, B)
    for j in members: orbit_of[j] = len(orbits)
    orbits.append(members)  # members[j] = (A,B) with A K_i B = K_j
print('orbit sizes', [len(o) for o in orbits])
result = []
for o in orbits:
    rep = min(o, key=lambda j: certs[j]['nodes'])
    # need, for every member j, (A,B) with A K_j B = K_rep: invert the stored map K_i -> K_j and compose
    A0, B0 = o[rep]  # K_base -> K_rep
    maps = {}
    for j, (A, B) in o.items():  # K_base -> K_j ; so K_j -> K_base is (A^-1, B^-1)
        maps[j] = (mm(A0, inv_of[A]), mm(inv_of[B], B0))
        Kj = kers[j]
        assert frozenset(mm(mm(maps[j][0], M), maps[j][1]) for M in Kj) == kers[rep]
    result.append({'rep': rep, 'rep_nodes': certs[rep]['nodes'], 'rep_tokens': certs[rep]['tokens'],
                   'members': {str(j): maps[j] for j in o}})
    print('orbit size', len(o), 'rep', rep, 'nodes', certs[rep]['nodes'],
          'max nodes in orbit', max(certs[j]['nodes'] for j in o))
json.dump({'aut_size': len(aut), 'orbits': result}, open(out, 'w'))
print('total nodes for representatives', sum(r['rep_nodes'] for r in result))
