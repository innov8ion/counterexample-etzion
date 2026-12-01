import sys
S=sys.argv[1]; B=int(sys.argv[2],16)
exec(open(S+'/proto.py').read().split("REPS={")[0])
I=0x8421
cond=lambda X: RANK[X]==4 and RANK[X^I]==4 and RANK[X^B]==4 and RANK[X^B^I]==4
T=[X for X in range(65536) if cond(X)]
Ts=set(T)
src=f'''/-! Spike: classification branch for normalizing element B = {hex(B)}. -/
namespace Spike
def row (M i : Nat) : Nat := (M >>> (4 * i)) &&& 15
def inv4 (a b c d : Nat) : Bool :=
  a != 0 && b != 0 && (a ^^^ b) != 0 && c != 0 && (a ^^^ c) != 0 && (b ^^^ c) != 0 &&
  (a ^^^ b ^^^ c) != 0 && d != 0 && (a ^^^ d) != 0 && (b ^^^ d) != 0 && (a ^^^ b ^^^ d) != 0 &&
  (c ^^^ d) != 0 && (a ^^^ c ^^^ d) != 0 && (b ^^^ c ^^^ d) != 0 && (a ^^^ b ^^^ c ^^^ d) != 0
def isInv (M : Nat) : Bool := inv4 (row M 0) (row M 1) (row M 2) (row M 3)
def Bm : Nat := {B}
def cond (X : Nat) : Bool := isInv X && isInv (X ^^^ 33825) && isInv (X ^^^ Bm) && isInv (X ^^^ Bm ^^^ 33825)
def countLo (hi : Nat) : Nat → Nat
  | 0 => 0
  | lo + 1 => countLo hi lo + (if cond (256 * hi + lo) then 1 else 0)
def countHi (off : Nat) : Nat → Nat
  | 0 => 0
  | hi + 1 => countHi off hi + countLo (off + hi) 256
def T : List Nat := {T}
def sortedLt : List Nat → Bool
  | a :: b :: r => a < b && sortedLt (b :: r)
  | _ => true
theorem T_sound : (T.all cond && sortedLt T && T.length == {len(T)}) = true := by decide +kernel
'''
for q in range(4):
    e=sum(1 for X in range(16384*q,16384*(q+1)) if cond(X))
    src+=f'theorem T_complete{q} : countHi {64*q} 64 = {e} := by decide +kernel\n'
src+='''def pairCount (L : List Nat) : Nat :=
  L.foldl (fun acc C => acc + (T.filter (fun D => C < D && cond (C ^^^ D))).length) 0
'''
n=len(T); k=8
for q in range(k):
    part=T[q*n//k:(q+1)*n//k]
    e=sum(1 for C in part for D in T if C<D and (C^D) in Ts)
    src+=f'theorem pairs{q} : pairCount (T.extract {q*n//k} {(q+1)*n//k}) = {e} := by decide +kernel\n'
src+='end Spike\n'
open(S+f'/Class_{hex(B)}.lean','w').write(src)
print('T',len(T),'pairs',sum(1 for i,C in enumerate(T) for D in T[i+1:] if (C^D) in Ts))
