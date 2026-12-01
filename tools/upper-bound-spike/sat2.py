import json,sys
PROP=True
sys.path.insert(0,'')  # no-op
exec(open(sys.argv[1]).read().split("REPS={")[0])  # reuse helpers (rank, span, dot, mulvec)
d=json.load(open(sys.argv[2]))['field']
Ub=d['Ub']; pairs=d['pairs']
planes=[];seen=set()
for a in range(1,16):
    for b in range(a+1,16):
        k=frozenset([a,b,a^b])
        if k not in seen: seen.add(k); planes.append((a,b))
def mat(c):
    M=0
    for k in range(12):
        if c>>k&1: M^=Ub[k]
    return M
# linear system over F2 in 40 vars; row = (mask, rhs). Reduced echelon dict pivot->row
def add_eq(sys_,mask,rhs):
    for p,(m,r) in sys_.items():
        if mask>>p&1: mask^=m; rhs^=r
    if mask==0: return None if rhs else sys_
    p=mask.bit_length()-1
    new={}
    for q,(m,r) in sys_.items():
        if m>>p&1: m^=mask; r^=rhs
        new[q]=(m,r)
    new[p]=(mask,rhs); return new
def value(sys_,mask):  # determined value of linear form or None
    rhs=0
    for p,(m,r) in sys_.items():
        if mask>>p&1: mask^=m; rhs^=r
    return rhs if mask==0 else None
def propagate(sys_,clauses):
    changed=True
    while changed:
        changed=False
        for (a,b) in clauses:
            va,vb=value(sys_,a),value(sys_,b)
            if va==1 or vb==1: continue
            if va==0 and vb==0: return None
            if va==0: sys_=add_eq(sys_,b,1); changed=True
            elif vb==0: sys_=add_eq(sys_,a,1); changed=True
            if sys_ is None: return None
    return sys_
def solve(clauses):
    nodes=0
    def go(sys_):
        nonlocal nodes; nodes+=1
        sys_=propagate(sys_,clauses) if PROP else sys_
        if sys_ is None: return False
        for (a,b) in clauses:
            va,vb=value(sys_,a),value(sys_,b)
            if va==1 or vb==1: continue
            if va==0 and vb==0: return False
            # branch a=1 | a=0,b=1
            s1=add_eq(sys_,a,1)
            if s1 is not None and go(s1): return True
            s2=add_eq(sys_,a,0)
            if s2 is not None:
                s2=add_eq(s2,b,1)
                if s2 is not None and go(s2): return True
            return False
        return True
    return go({}),nodes
tot=0;mx=0
for (p,q) in pairs:
    # K = {c : dot(p,c)=0 and dot(q,c)=0}; basis of K in U-coords
    K=[c for c in range(4096) if dot(p,c)==0 and dot(q,c)==0]
    Kb=[];sp={0}
    for c in K:
        if c not in sp: Kb.append(c); sp|={x^c for x in sp}
    assert len(Kb)==10
    Kc={}
    for e in range(1024):
        c=0
        for k in range(10):
            if e>>k&1: c^=Kb[k]
        Kc[c]=e
    clauses=[]
    for (n1,n2) in planes:
        W=[c for c in K if c and mulvec(mat(c),n1)==0 and mulvec(mat(c),n2)==0]
        assert len(W)==3
        for c in W:
            e=Kc[c]
            # R(w).n = sum_k e_k * sum_j r[k][j] n_j ; var index 4k+j
            def form(n): return sum(1<<(4*k+j) for k in range(10) if e>>k&1 for j in range(4) if n>>j&1)
            clauses.append((form(n1),form(n2)))
    sat,nodes=solve(clauses); tot+=nodes; mx=max(mx,nodes)
    assert not sat
print('all 70 UNSAT; total nodes',tot,'max per instance',mx)
