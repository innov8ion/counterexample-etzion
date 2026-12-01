# Classification data + certificates for the reduced enumeration:
#   T0 = {X : X, X+I invertible};  B-normalization: for X in T0, P with P X P^-1 in CANON_B;
#   T_B = {X in T0 : X+B in T0};  C-normalization: for C in T_B, Q in Cent(B) with Q C Q^-1 a C-rep;
#   for each C-rep and D in T_B with D != C and C+D in T_B: (P, Q, k) with P X Q in S_k for X in {I,B,C,D}.
import json, os, sys
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'common.py')).read())
out = sys.argv[1]
INV = [M for M in range(65536) if RANK[M] == 4]
INVOF = {A: inverse(A) for A in INV}
T0 = [X for X in INV if RANK[X ^ I] == 4]; T0s = set(T0)
# B-normalization certificates
canon_of = {}
for k, B in enumerate(CANON_B):
    for P in INV:
        X = mm(mm(INVOF[P], B), P)  # P X P^-1 = B
        if X in T0s and X not in canon_of: canon_of[X] = (k, P)
assert len(canon_of) == len(T0)
SPANS = {name: set(span(b)) for name, b in REPS.items()}
NAMES = list(REPS)
space_cert = {}
CENT = {B: [P for P in INV if mm(P, B) == mm(B, P)] for B in CANON_B}
def lr_cert(space_basis):
    # P X Q in S_k for X in space_basis = [I, B, C, D]. With Q = P^-1 s (s in S_k \ 0) the condition on
    # X = B reads P B P^-1 in S_k s^-1, so P = P_Y c with P_Y B P_Y^-1 = Y and c in Cent(B).
    key = frozenset(span(space_basis))
    if key in space_cert: return space_cert[key]
    B = space_basis[1]; kB = CANON_B.index(B)
    for ki, name in enumerate(NAMES):
        Sk = SPANS[name]
        for s in Sk:
            if s == 0: continue
            si = INVOF[s]
            for y in Sk:
                Y = mm(y, si)
                if Y not in canon_of or canon_of[Y][0] != kB: continue
                PY = INVOF[canon_of[Y][1]]          # PY B PY^-1 = Y
                for c in CENT[B]:
                    P = mm(PY, c); Q = mm(INVOF[P], s)
                    if all(mm(mm(P, X), Q) in Sk for X in space_basis[1:]):
                        space_cert[key] = (P, Q, ki); return space_cert[key]
    raise Exception('no certificate')
data = {'T0_len': len(T0), 'branches': []}
for B in CANON_B:
    TB = [X for X in T0 if (X ^ B) in T0s]; TBs = set(TB)
    cent = [P for P in INV if mm(P, B) == mm(B, P)]
    reps, cnorm = [], {}
    for C in TB:
        if C in cnorm: continue
        orb = {}
        for P in cent:
            Y = mm(mm(P, C), INVOF[P])
            orb.setdefault(Y, P)
        r = min(orb)
        reps.append(r)
        # for each Y in orbit, Q with Q Y Q^-1 = r: Q = P_r * P_Y^-1 where P_Y C P_Y^-1 = Y
        for Y, PY in orb.items():
            cnorm[Y] = (mm(orb[r], INVOF[PY]), r)
    reps.sort()
    pairs = {C: [D for D in TB if D != C and (C ^ D) in TBs] for C in reps}
    certs = {C: [lr_cert([I, B, C, D]) for D in pairs[C]] for C in reps}
    data['branches'].append({'B': B, 'TB': TB, 'reps': reps,
                             'cnorm': [cnorm[C] for C in TB],
                             'pairs': [[(D,) + certs[C][i] for i, D in enumerate(pairs[C])] for C in reps]})
    print(f'B={hex(B)} |T_B|={len(TB)} reps={len(reps)} pairs={sum(len(v) for v in pairs.values())} spaces so far={len(space_cert)}', flush=True)
data['bnorm'] = [canon_of[X] for X in T0]
data['T0'] = T0
json.dump(data, open(out, 'w'))
from collections import Counter
print('space classes', Counter(NAMES[v[2]] for v in space_cert.values()))
