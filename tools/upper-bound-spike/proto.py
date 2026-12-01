# Upper-bound search prototype. Matrix = 16-bit int, bit 4i+j = entry (row i, col j).
import itertools, time, sys, json
def rows(M): return [(M>>(4*i))&15 for i in range(4)]
def rank4(M):
    vs=rows(M); r=0
    for bit in range(4):
        p=next((i for i in range(r,4) if vs[i]>>bit&1),None)
        if p is None: continue
        vs[r],vs[p]=vs[p],vs[r]
        for i in range(4):
            if i!=r and vs[i]>>bit&1: vs[i]^=vs[r]
        r+=1
    return r
RANK=[rank4(M) for M in range(65536)]
def mulvec(M,n):  # M * column vector n (4-bit), returns 4-bit
    return sum(((bin(r&n).count('1')&1)<<i) for i,r in enumerate(rows(M)))
def span(basis):
    out=[0]
    for b in basis: out+= [x^b for x in out]
    return out
def dot(a,b): return bin(a&b).count('1')&1
REPS={'field':[0x829f,0x41de,0x29f7,0x1dea],'II':[0x2ba7,0x8421,0xe395,0x16fb],'III':[0x263e,0x53b7,0x8421,0x3842]}
planes=[]  # 2-dim subspaces of F2^4 as (n1,n2) canonical
seen=set()
for a in range(1,16):
    for b in range(a+1,16):
        key=frozenset([a,b,a^b])
        if key in seen: continue
        seen.add(key); planes.append((a,b))
assert len(planes)==35
def analyse(name,Sb):
    Sset=span(Sb); assert len(set(Sset))==16 and all(RANK[x]==4 for x in Sset if x)
    U=[M for M in range(65536) if all(dot(M,s)==0 for s in Sb)]
    assert len(U)==4096 and all(RANK[M]>=2 for M in U if M)
    # basis of U: greedy
    Ub=[];sp={0}
    for M in U:
        if M not in sp: Ub.append(M); sp|={x^M for x in sp}
        if len(Ub)==12: break
    coord={}
    for c in range(4096):
        M=0
        for k in range(12):
            if c>>k&1: M^=Ub[k]
        coord[M]=c
    VN=[]
    for (n1,n2) in planes:
        V=[coord[M] for M in U if mulvec(M,n1)==0 and mulvec(M,n2)==0]
        assert len(V)==16, len(V)
        # basis
        b=[];sp={0}
        for v in V:
            if v not in sp: b.append(v); sp|={x^v for x in sp}
        VN.append(b)
    good=[phi for phi in range(1,4096) if all(any(dot(phi,v) for v in b) for b in VN)]
    G=set(good)
    pairs=[(p,q) for p in good for q in good if p<q and (p^q) in G and p<(p^q) and q<(p^q)]
    print(name,'|good|=',len(good),'valid annihilators=',len(pairs)); sys.stdout.flush()
    return Ub,coord,VN,good,pairs
res={k:analyse(k,v) for k,v in REPS.items()}
json.dump({k:{'Ub':v[0],'good':v[3],'pairs':v[4]} for k,v in res.items()},open(sys.argv[1],'w'))
