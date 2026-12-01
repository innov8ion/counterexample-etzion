import itertools
cols=[(1,0,8,21,0,0),(2,0,16,15,0,0),(4,0,5,30,0,0),(8,0,10,25,0,0),(16,0,20,23,0,0),
(0,1,6,28,0,0),(0,2,12,29,0,0),(0,4,24,31,0,0),(0,8,21,27,0,0),(0,16,15,19,0,0),(0,0,11,6,0,1)]
H=(5,5,5,5,1,1)
def rank(vs):
    vs=[v for v in vs]; r=0
    for bit in range(8):
        piv=next((i for i in range(r,len(vs)) if vs[i]>>bit&1),None)
        if piv is None: continue
        vs[r],vs[piv]=vs[piv],vs[r]
        for i in range(len(vs)):
            if i!=r and vs[i]>>bit&1: vs[i]^=vs[r]
        r+=1
    return r
# support check: column j uses bits < H[j]
assert all(c< (1<<H[j]) for g in cols for j,c in enumerate(g))
dist={}
for m in range(2048):
    v=[0]*6
    for i in range(11):
        if m>>i&1: v=[a^b for a,b in zip(v,cols[i])]
    r=rank(v); dist[r]=dist.get(r,0)+1
print("rank distribution",sorted(dist.items()))
def nu(c,d): return min(sum(max(0,c[i]-d+j+1) for i in range(j,len(c))) for j in range(d))
print("nu_min(E,3)=",nu(H,3), [sum(max(0,H[i]-3+j+1) for i in range(j,6)) for j in range(3)])
