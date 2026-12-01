# Emit, for each of the 70 field-class kernels, its 105 clauses and a token-stream
# refutation certificate whose semantics mirror the Lean checker exactly.
import json,sys
exec(open(sys.argv[1]).read().split("REPS={")[0])
d=json.load(open(sys.argv[2]))['field']; Ub=d['Ub']; pairs=d['pairs']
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
# --- linear system: list of (mask,rhs) sorted by mask descending (distinct top bits)
def red(sys_,f,r):
    for (m,rr) in sys_:
        if f^m < f: f^=m; r^=rr
    return f,r
def add(sys_,f,r):
    f,r=red(sys_,f,r)
    if f==0: return sys_ if r==0 else None
    out=[x for x in sys_ if x[0]>f]+[(f,r)]+[x for x in sys_ if x[0]<f]
    return out
def det0(sys_,f):  # determined to be 0?
    f,r=red(sys_,f,0); return f==0 and r==0
def det1(sys_,f):
    f,r=red(sys_,f,0); return f==0 and r==1
PROP,CONF,BR=None,120,121
def node(sys_,cl,out,stats):
    stats[0]+=1
    while True:
        unit=None
        for i,(a,b) in enumerate(cl):
            if det1(sys_,a) or det1(sys_,b): continue
            a0,b0=det0(sys_,a),det0(sys_,b)
            if a0 and b0: out+= [CONF,i]; return
            if a0 or b0: unit=(i,a,b,a0); break
        if unit is None: break
        i,a,b,a0=unit; out.append(i)
        sys_=add(sys_, b if a0 else a, 1)
        if sys_ is None: return
    for i,(a,b) in enumerate(cl):
        if det1(sys_,a) or det1(sys_,b): continue
        out+=[BR,i]
        l=add(sys_,a,1)
        if l is not None: node(l,cl,out,stats)
        r=add(sys_,a,0)
        if r is not None: r=add(r,b,1)
        if r is not None: node(r,cl,out,stats)
        return
    raise Exception('SAT!')
insts=[]
for (p,q) in pairs:
    K=[c for c in range(4096) if dot(p,c)==0 and dot(q,c)==0]
    Kb=[];sp={0}
    for c in K:
        if c not in sp: Kb.append(c); sp|={x^c for x in sp}
    Kc={}
    for e in range(1024):
        c=0
        for k in range(10):
            if e>>k&1: c^=Kb[k]
        Kc[c]=e
    cl=[]
    for (n1,n2) in planes:
        W=[c for c in K if c and mulvec(mat(c),n1)==0 and mulvec(mat(c),n2)==0]
        for c in W:
            e=Kc[c]
            form=lambda n: sum(1<<(4*k+j) for k in range(10) if e>>k&1 for j in range(4) if n>>j&1)
            cl.append((form(n1),form(n2)))
    out=[];stats=[0]
    node([],cl,out,stats)
    packed=sum(t<<(8*i) for i,t in enumerate(out))
    insts.append({'p':p,'q':q,'clauses':cl,'tokens':len(out),'nodes':stats[0],'packed':hex(packed)})
json.dump(insts,open(sys.argv[3],'w'))
print('instances',len(insts),'total nodes',sum(i['nodes'] for i in insts),'max nodes',max(i['nodes'] for i in insts),
      'total tokens',sum(i['tokens'] for i in insts),'max tokens',max(i['tokens'] for i in insts))
