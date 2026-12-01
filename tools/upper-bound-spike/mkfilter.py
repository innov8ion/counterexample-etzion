import json,sys
S=sys.argv[1]
exec(open(S+'/proto.py').read().split("REPS={")[0])
REPS={'field':[0x829f,0x41de,0x29f7,0x1dea],'II':[0x2ba7,0x8421,0xe395,0x16fb],'III':[0x263e,0x53b7,0x8421,0x3842]}
d=json.load(open(S+'/proto_out.json'))
planes=[];seen=set()
for a in range(1,16):
    for b in range(a+1,16):
        k=frozenset([a,b,a^b])
        if k not in seen: seen.add(k); planes.append((a,b))
src='''/-! Spike: good-functional filter for one MRD class, with its V_N data checked. -/
namespace Spike
def row (M i : Nat) : Nat := (M >>> (4 * i)) &&& 15
def par4 (x : Nat) : Nat := (x ^^^ (x >>> 1) ^^^ (x >>> 2) ^^^ (x >>> 3)) &&& 1
def par16 (x : Nat) : Nat := par4 ((x ^^^ (x >>> 4) ^^^ (x >>> 8) ^^^ (x >>> 12)) &&& 15)
/-- `M n = 0` for a column vector `n`. -/
def kills (M n : Nat) : Bool :=
  par4 (row M 0 &&& n) == 0 && par4 (row M 1 &&& n) == 0 && par4 (row M 2 &&& n) == 0 &&
  par4 (row M 3 &&& n) == 0
def matOf : List Nat → Nat → Nat
  | [], _ => 0
  | b :: bs, c => (if c &&& 1 = 1 then b else 0) ^^^ matOf bs (c >>> 1)
def indep4 (a b c d : Nat) : Bool :=
  a != 0 && b != 0 && (a ^^^ b) != 0 && c != 0 && (a ^^^ c) != 0 && (b ^^^ c) != 0 &&
  (a ^^^ b ^^^ c) != 0 && d != 0 && (a ^^^ d) != 0 && (b ^^^ d) != 0 && (a ^^^ b ^^^ d) != 0 &&
  (c ^^^ d) != 0 && (a ^^^ c ^^^ d) != 0 && (b ^^^ c ^^^ d) != 0 && (a ^^^ b ^^^ c ^^^ d) != 0
/-- Data for V_N: plane basis `n1 n2` and four U-coordinate vectors. -/
structure VEntry where
  n1 : Nat
  n2 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
def VEntry.vs (e : VEntry) : List Nat := [e.v1, e.v2, e.v3, e.v4]
def VEntry.ok (Ub : List Nat) (e : VEntry) : Bool :=
  e.vs.all (fun v => kills (matOf Ub v) e.n1 && kills (matOf Ub v) e.n2) &&
  indep4 e.v1 e.v2 e.v3 e.v4
def good (V : List VEntry) (phi : Nat) : Bool :=
  V.all (fun e => e.vs.any (fun v => par16 (phi &&& v) == 1))
def goodUpTo (V : List VEntry) : Nat → List Nat
  | 0 => []
  | n + 1 => if good V (n + 1) then (n + 1) :: goodUpTo V n else goodUpTo V n
def annPairs (G : List Nat) : List (Nat × Nat) :=
  G.flatMap (fun p => (G.filter (fun q => p < q && p < (p ^^^ q) && q < (p ^^^ q) &&
    G.contains (p ^^^ q))).map (fun q => (p, q)))
'''
for name in ['field','III','II']:
    Sb=REPS[name]; Ub=d[name]['Ub']
    span12={}
    for c in range(4096):
        M=0
        for k in range(12):
            if c>>k&1: M^=Ub[k]
        span12[M]=c
    ents=[]
    for (n1,n2) in planes:
        V=[span12[M] for M in span12 if mulvec(M,n1)==0 and mulvec(M,n2)==0]
        b=[];sp={0}
        for v in V:
            if v not in sp: b.append(v); sp|={x^v for x in sp}
        ents.append(f'⟨{n1}, {n2}, {b[0]}, {b[1]}, {b[2]}, {b[3]}⟩')
    good=sorted(d[name]['good'],reverse=True)
    pairs=sorted((min(p,q),max(p,q)) for p,q in d[name]['pairs'])
    src+=f'\ndef Ub_{name} : List Nat := {Ub}\ndef V_{name} : List VEntry := [\n  '+',\n  '.join(ents)+']\n'
    src+=f'theorem Vok_{name} : V_{name}.all (VEntry.ok Ub_{name}) = true := by decide +kernel\n'
    src+=f'theorem good_{name} : goodUpTo V_{name} 4095 = {good} := by decide +kernel\n'
    exp=sorted(pairs)
    src+=f'theorem ann_{name} : (annPairs (goodUpTo V_{name} 4095)).length = {len(pairs)} := by decide +kernel\n'
src+='end Spike\n'
open(S+'/Filter.lean','w').write(src)
print('ok')
