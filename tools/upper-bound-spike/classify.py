import sys,time
exec(open(sys.argv[1]).read().split("REPS={")[0])
def mm(A,B):  # matrix product, rows of A times B
    ra=rows(A); rb=rows(B); out=0
    for i in range(4):
        r=0
        for k in range(4):
            if ra[i]>>k&1: r^=rb[k]
        out|=r<<(4*i)
    return out
I=0x8421
assert mm(I,0x1234)==0x1234
INV=[M for M in range(65536) if RANK[M]==4]
NOEIG=[B for B in INV if RANK[B^I]==4]
print('invertible',len(INV),'B with B,B+I invertible',len(NOEIG))
# conjugacy classes among NOEIG
inv={}
for A in INV:
    for X in INV:
        pass
    break
# compute inverses
invof={}
for A in INV:
    for X in INV:
        if mm(A,X)==I: invof[A]=X;break
classes=[];cls={}
for B in NOEIG:
    if B in cls: continue
    orb={mm(mm(P,B),invof[P]) for P in INV}
    for x in orb: cls[x]=len(classes)
    classes.append(min(orb))
print('conjugacy classes',len(classes),[hex(c) for c in classes])
REPS={'field':[0x829f,0x41de,0x29f7,0x1dea],'II':[0x2ba7,0x8421,0xe395,0x16fb],'III':[0x263e,0x53b7,0x8421,0x3842]}
tot_pairs=0;spaces=set()
for B in classes:
    T=[X for X in range(65536) if RANK[X]==4 and RANK[X^I]==4 and RANK[X^B]==4 and RANK[X^B^I]==4]
    Ts=set(T); cnt=0
    for i,C in enumerate(T):
        for D in T[i+1:]:
            if (C^D) in Ts:
                cnt+=1
                spaces.add(frozenset(span([I,B,C,D])))
    tot_pairs+=len(T)*(len(T)-1)//2
    print('B',hex(B),'|T|',len(T),'good pairs',cnt)
print('distinct normalized spaces',len(spaces),'pair checks total',tot_pairs)
