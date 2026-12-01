#!/bin/bash
# usage: bench.sh DIR variant blocks expected
S=$1; v=$2; k=$3; e=$4
f=$S/B_${v}_${k}.lean
cat > $f <<EOF
namespace Spike
def row (M i : Nat) : Nat := (M >>> (4 * i)) &&& 15
def rowSpan (M : Nat) : List Nat :=
  let s0 := [0]
  let s1 := s0 ++ s0.map (· ^^^ row M 0)
  let s2 := s1 ++ s1.map (· ^^^ row M 1)
  let s3 := s2 ++ s2.map (· ^^^ row M 2)
  s3 ++ s3.map (· ^^^ row M 3)
def invList (M : Nat) : Bool := !(rowSpan M).tail.contains 0
def inv4 (a b c d : Nat) : Bool :=
  a != 0 && b != 0 && (a ^^^ b) != 0 && c != 0 && (a ^^^ c) != 0 && (b ^^^ c) != 0 &&
  (a ^^^ b ^^^ c) != 0 && d != 0 && (a ^^^ d) != 0 && (b ^^^ d) != 0 && (a ^^^ b ^^^ d) != 0 &&
  (c ^^^ d) != 0 && (a ^^^ c ^^^ d) != 0 && (b ^^^ c ^^^ d) != 0 && (a ^^^ b ^^^ c ^^^ d) != 0
def invBits (M : Nat) : Bool := inv4 (row M 0) (row M 1) (row M 2) (row M 3)
def countLo (hi : Nat) : Nat → Nat
  | 0 => 0
  | lo + 1 => countLo hi lo + (if $v (256 * hi + lo) then 1 else 0)
def countHi : Nat → Nat
  | 0 => 0
  | hi + 1 => countHi hi + countLo ((hi * 97 + 13) % 256) 256
theorem t : countHi $k = $e := by decide +kernel
end Spike
EOF
/usr/bin/time -l lake env lean $f > $f.out 2>&1
st=$?
echo "$v blocks=$k exit=$st $(awk '/real/{printf "time=%ss ", $1} /maximum resident/{printf "RSS=%dMB", $1/1048576}' $f.out) $(grep -m1 error $f.out)"
