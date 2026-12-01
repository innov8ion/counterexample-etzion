# Sizing for the reduced classification: T0 scan once; T_B = {X in T0 : X+B in T0};
# C normalized up to conjugation by the centralizer of B (which fixes I and B).
import sys
exec(open(sys.argv[1]).read().split("REPS={")[0])
exec(open('orbits.py').read().split("Sb = [")[0].split("I = 0x8421")[1].replace('exec(', '#'))  # mm, tr
I = 0x8421
def inverse(A):
    r = rows(A); e = [1 << i for i in range(4)]
    for col in range(4):
        p = next(i for i in range(col, 4) if r[i] >> col & 1)
        r[col], r[p] = r[p], r[col]; e[col], e[p] = e[p], e[col]
        for i in range(4):
            if i != col and r[i] >> col & 1: r[i] ^= r[col]; e[i] ^= e[col]
    return sum(e[i] << (4 * i) for i in range(4))
INV = [M for M in range(65536) if RANK[M] == 4]
T0 = [X for X in INV if RANK[X ^ I] == 4]; T0s = set(T0)
print('|T0| =', len(T0))
canon = [0x125a, 0x125b, 0x125c, 0x125d, 0x1269]
tot_pairs = 0; tot_spaces = 0; checks = 0
for B in canon:
    TB = [X for X in T0 if (X ^ B) in T0s]; TBs = set(TB)
    cent = [P for P in INV if mm(P, B) == mm(B, P)]
    seen = set(); reps = []
    for C in TB:
        if C in seen: continue
        orb = {mm(mm(P, C), inverse(P)) for P in cent}
        seen |= orb; reps.append(min(orb))
    pairs = [(C, D) for C in reps for D in TB if D != C and (C ^ D) in TBs]
    spaces = {frozenset(span([I, B, C, D])) for C, D in pairs}
    checks += len(reps) * len(TB)
    tot_pairs += len(pairs); tot_spaces += len(spaces)
    print(f'B={hex(B)} |T_B|={len(TB)} |Cent(B)|={len(cent)} C-reps={len(reps)} pair checks={len(reps)*len(TB)} valid pairs={len(pairs)} spaces={len(spaces)}')
print('total pair checks', checks, 'valid pairs', tot_pairs, 'distinct spaces', tot_spaces)
