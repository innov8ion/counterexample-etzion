# Emit Opt.lean: the optimized kernel-check slice of the whole upper-bound computation
# (classification with certificates, good-functional filter, SAT orbit representatives and
# orbit transport). Usage: mkopt.py WORK_DIR  (reads proto_out.json, certs.json, orbits.json,
# classcerts.json from WORK_DIR; writes WORK_DIR/Opt.lean).
import json, os, sys
here = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(here, 'common.py')).read())
W = sys.argv[1]
proto = json.load(open(os.path.join(W, 'proto_out.json')))
certs = json.load(open(os.path.join(W, 'certs.json')))
orbits = json.load(open(os.path.join(W, 'orbits.json')))['orbits']
cc = json.load(open(os.path.join(W, 'classcerts.json')))

def lst(xs, per=12):
    xs = [str(x) for x in xs]
    lines = [', '.join(xs[i:i + per]) for i in range(0, len(xs), per)]
    return '[' + ',\n  '.join(lines) + ']'
def tup(t): return '(' + ', '.join(str(x) for x in t) + ')'

src = open(os.path.join(here, 'OptPrims.lean.in')).read() + open(os.path.join(here, 'OptSat.lean.in')).read()
# Bool-valued conditionals: use `bif` (cond) rather than `if` on `b = true`.
for pat in ['if Nat.blt', 'if eqN', 'if det0', 'if p (base', 'if good V']:
    src = src.replace(pat, 'b' + pat)
src = src.replace('(if eqN p.2 0 then', '(bif eqN p.2 0 then')

out = [src, '\n/-! ## Classification -/\n']
out.append('theorem spread_reps_ok : ([0, 1, 2].all fun k => (List.range 65536).all fun X => !inS k X || eqN X 0 || isInv X) = true := by decide +kernel\n'
           if False else '')
# the three representatives are spread sets: their 15 nonzero elements are invertible
for k, name in enumerate(REPS):
    elems = [x for x in span(REPS[name]) if x]
    out.append(f'theorem spread{k}_ok : ({lst(elems)} : List Nat).all isInv = true := by decide +kernel\n')
T0 = cc['T0']; bn = cc['bnorm']
chunks = []
for k in range(16):
    ch = [(x, c) for x, c in zip(T0, bn) if 4096 * k <= x < 4096 * (k + 1)]
    chunks.append(ch)
    out.append(f'def T0c{k} : List Nat := {lst([x for x, _ in ch])}\n')
    out.append(f'theorem T0c{k}_eq : (scanDesc inT0 {4096 * k} 4096).reverse = T0c{k} := by decide +kernel\n')
    out.append(f'def bn{k} : List (Nat × Nat) := {lst([tup(c) for _, c in ch], 6)}\n')
    out.append(f'theorem bn{k}_ok : allZip bnormOk T0c{k} bn{k} = true := by decide +kernel\n')
out.append('def T0 : List Nat := ' + ' ++ '.join(f'T0c{k}' for k in range(16)) + '\n')
for i, br in enumerate(cc['branches']):
    B = br['B']
    out.append(f'def TB{i} : List Nat := {lst(br["TB"])}\n')
    out.append(f'theorem TB{i}_eq : T0.filter (fun X => inT0 (Nat.xor X {B})) = TB{i} := by decide +kernel\n')
    out.append(f'def reps{i} : List Nat := {lst(br["reps"])}\n')
    out.append(f'def cn{i} : List (Nat × Nat) := {lst([tup(c) for c in br["cnorm"]], 6)}\n')
    out.append(f'theorem cn{i}_ok : allZip (cnormOk {B} reps{i}) TB{i} cn{i} = true := by decide +kernel\n')
    reps, pairs = br['reps'], br['pairs']
    parts = 4
    for p in range(parts):
        lo, hi = p * len(reps) // parts, (p + 1) * len(reps) // parts
        if lo == hi: continue
        out.append(f'def pr{i}_{p} : List (List (Nat × Nat × Nat × Nat)) := [\n  ' +
                   ',\n  '.join(lst([tup(c) for c in pairs[r]], 4) for r in range(lo, hi)) + ']\n')
        out.append(f'theorem pr{i}_{p}_ok : allZip (pairsOk {B} TB{i}) (reps{i}.extract {lo} {hi}) pr{i}_{p} = true := by decide +kernel\n')

out.append('\n/-! ## Good-functional filter -/\n')
planes = []; seen = set()
for a in range(1, 16):
    for b in range(a + 1, 16):
        key = frozenset([a, b, a ^ b])
        if key not in seen: seen.add(key); planes.append((a, b))
def mulvec(M, n): return sum(((bin(r & n).count('1') & 1) << i) for i, r in enumerate(rows(M)))
for name in REPS:
    Ub = proto[name]['Ub']
    span12 = {}
    for c in range(4096):
        M = 0
        for k in range(12):
            if c >> k & 1: M ^= Ub[k]
        span12[M] = c
    ents = []
    for (n1, n2) in planes:
        V = [span12[M] for M in span12 if mulvec(M, n1) == 0 and mulvec(M, n2) == 0]
        bs = []; sp = {0}
        for v in V:
            if v not in sp: bs.append(v); sp |= {x ^ v for x in sp}
        ents.append(f'⟨{n1}, {n2}, {bs[0]}, {bs[1]}, {bs[2]}, {bs[3]}⟩')
    good = sorted(proto[name]['good'], reverse=True)
    out.append(f'def Ub_{name} : List Nat := {Ub}\ndef V_{name} : List VEntry := [\n  ' + ',\n  '.join(ents) + ']\n')
    out.append(f'theorem Vok_{name} : V_{name}.all (VEntry.ok Ub_{name}) = true := by decide +kernel\n')
    out.append(f'def good_{name} : List Nat := {good}\n')
    out.append(f'theorem good_{name}_eq : goodUpTo V_{name} 4095 = good_{name} := by decide +kernel\n')
    out.append(f'theorem ann_{name} : (annPairs good_{name}).length = {len(proto[name]["pairs"])} := by decide +kernel\n')

out.append('\n/-! ## SAT orbit representatives and transport -/\n')
Ub = proto['field']['Ub']
def mat(c):
    M = 0
    for k in range(12):
        if c >> k & 1: M ^= Ub[k]
    return M
def functional_matrix(p):
    # Phi with <Phi, Ub_k> = bit k of p, by brute force over the 2^16 matrices (cached per p)
    target = [p >> k & 1 for k in range(12)]
    for Phi in range(65536):
        if all((bin(Phi & Ub[k]).count('1') & 1) == target[k] for k in range(12)): return Phi
    raise Exception('no Phi')
def kernel_basis(p, q):
    K = [c for c in range(4096) if (bin(p & c).count('1') & 1) == 0 and (bin(q & c).count('1') & 1) == 0]
    bs = []; sp = {0}
    for c in K:
        if c not in sp: bs.append(c); sp |= {x ^ c for x in sp}
    return [mat(c) for c in bs]
for o in orbits:
    r = o['rep']; I_ = certs[r]
    out.append(f'def cl{r} : List (Nat × Nat) := {lst([tup(c) for c in I_["clauses"]], 4)}\n')
    out.append(f'def cert{r} : Nat := {I_["packed"]}\n')
    out.append(f'theorem refutes{r} : refutes cl{r} {I_["tokens"] + 1} cert{r} = true := by decide +kernel\n')
    Pp, Pq = functional_matrix(I_['p']), functional_matrix(I_['q'])
    members = sorted(o['members'].items(), key=lambda kv: int(kv[0]))
    items = []
    for j, (A, B) in members:
        Kb = kernel_basis(certs[int(j)]['p'], certs[int(j)]['q'])
        items.append(f'({A}, {B}, {Kb})')
    out.append(f'def tr{r} : List (Nat × Nat × List Nat) := [\n  ' + ',\n  '.join(items) + ']\n')
    out.append(f'theorem tr{r}_ok : tr{r}.all (fun t => transportOk {Pp} {Pq} t.1 t.2.1 t.2.2) = true := by decide +kernel\n')
out.append('end Opt\n')
open(os.path.join(W, 'Opt.lean'), 'w').write(''.join(out))
print('wrote', os.path.join(W, 'Opt.lean'), sum(s.count('theorem ') for s in out), 'theorems')
