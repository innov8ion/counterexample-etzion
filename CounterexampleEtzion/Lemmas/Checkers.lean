module

@[expose] public section

/-!
# Executable checkers

Boolean functions on natural-number bitmasks that Lean's kernel evaluates in the
`decide +kernel` certificate theorems under `Lemmas/Cert/`. They are written with the
kernel-accelerated `Nat` primitives directly. Nothing here is trusted: every checker is linked
to its Mathlib meaning by a lemma in `Lemmas/CheckersSpec.lean` or by a soundness theorem.

Encodings. A binary `4 × 4` matrix is a number below `2 ^ 16` whose bit `4 * i + j` is the entry
in row `i`, column `j` (the convention of arXiv:2608.08478v2, Section 4). A vector of `𝔽₂ ^ 4` is
a number below `16`. A binary `5 × 6` matrix is a number below `2 ^ 30` with bit `6 * i + j`.
-/

namespace CounterexampleEtzion

/-! ### Primitives -/

/-- `x ≠ 0`. -/
def nz (x : Nat) : Bool := Nat.ble 1 x

/-- `x = y`. -/
def eqN (x y : Nat) : Bool := Nat.beq x y

/-- Bit `k` of `x`, as `0` or `1`. -/
def bitAt (x k : Nat) : Nat := Nat.land (Nat.shiftRight x k) 1

/-- Membership in a list of numbers. -/
def memN (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => eqN x y || memN x ys

/-- Pointwise check of two lists of equal length. -/
def allZip {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && allZip f as bs
  | _, _ => false

/-- The numbers `x` with `base ≤ x < base + n` and `p x`, in descending order. -/
def scanDesc (p : Nat → Bool) (base : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => bif p (base + n) then (base + n) :: scanDesc p base n else scanDesc p base n

/-- The XOR of the members of `l` selected by the bits of `c` (bit `a` selects `l[a]`). -/
def xorSel : List Nat → Nat → Nat
  | [], _ => 0
  | b :: bs, c => Nat.xor (Nat.mul (Nat.land c 1) b) (xorSel bs (Nat.shiftRight c 1))

/-- `x` is the XOR of a sublist of `l`. -/
def inSpan (x : Nat) : List Nat → Bool
  | [] => eqN x 0
  | s :: ss => inSpan x ss || inSpan (Nat.xor x s) ss

/-- No nonempty sub-XOR of `a, b, c, d` vanishes: they are linearly independent over `𝔽₂`. -/
def inv4 (a b c d : Nat) : Bool :=
  nz a && nz b && nz (Nat.xor a b) && nz c && nz (Nat.xor a c) && nz (Nat.xor b c) &&
  nz (Nat.xor (Nat.xor a b) c) && nz d && nz (Nat.xor a d) && nz (Nat.xor b d) &&
  nz (Nat.xor (Nat.xor a b) d) && nz (Nat.xor c d) && nz (Nat.xor (Nat.xor a c) d) &&
  nz (Nat.xor (Nat.xor b c) d) && nz (Nat.xor (Nat.xor (Nat.xor a b) c) d)

/-! ### Binary `4 × 4` matrices -/

/-- Row `i` of a `4 × 4` matrix code, as a number below `16`. -/
def row (M i : Nat) : Nat := Nat.land (Nat.shiftRight M (4 * i)) 15

/-- The matrix is invertible: its four rows are linearly independent. -/
def isInv (M : Nat) : Bool := inv4 (row M 0) (row M 1) (row M 2) (row M 3)

/-- The row vector `r` times the matrix with rows `b0, b1, b2, b3`. -/
def rowMul (r b0 b1 b2 b3 : Nat) : Nat :=
  Nat.xor (Nat.xor (Nat.mul (bitAt r 0) b0) (Nat.mul (bitAt r 1) b1))
    (Nat.xor (Nat.mul (bitAt r 2) b2) (Nat.mul (bitAt r 3) b3))

/-- `A` times the matrix with rows `b0, b1, b2, b3`. -/
def mm4 (A b0 b1 b2 b3 : Nat) : Nat :=
  Nat.lor (Nat.lor (rowMul (row A 0) b0 b1 b2 b3) (Nat.shiftLeft (rowMul (row A 1) b0 b1 b2 b3) 4))
    (Nat.lor (Nat.shiftLeft (rowMul (row A 2) b0 b1 b2 b3) 8)
      (Nat.shiftLeft (rowMul (row A 3) b0 b1 b2 b3) 12))

/-- Matrix product `A * B`. -/
def mm (A B : Nat) : Nat := mm4 A (row B 0) (row B 1) (row B 2) (row B 3)

/-- Parity of the four low bits. -/
def par4 (x : Nat) : Nat :=
  Nat.land (Nat.xor (Nat.xor x (Nat.shiftRight x 1))
    (Nat.xor (Nat.shiftRight x 2) (Nat.shiftRight x 3))) 1

/-- Parity of the sixteen low bits. -/
def par16 (x : Nat) : Nat :=
  par4 (Nat.land (Nat.xor (Nat.xor x (Nat.shiftRight x 4))
    (Nat.xor (Nat.shiftRight x 8) (Nat.shiftRight x 12))) 15)

/-- Frobenius product `∑ A i j * B i j` over `𝔽₂`, as `0` or `1`. -/
def dot (A B : Nat) : Nat := par16 (Nat.land A B)

/-- `M` times the column vector `n` is zero. -/
def kills (M n : Nat) : Bool :=
  eqN (par4 (Nat.land (row M 0) n)) 0 && eqN (par4 (Nat.land (row M 1) n)) 0 &&
  eqN (par4 (Nat.land (row M 2) n)) 0 && eqN (par4 (Nat.land (row M 3) n)) 0

/-- The identity matrix. -/
def idMask : Nat := 33825

/-! ### Classification of binary four-dimensional spread sets -/

/-- `X` and `X + 1` are invertible. -/
def inT0 (X : Nat) : Bool := isInv X && isInv (Nat.xor X idMask)

/-- `Y`, `Y + 1`, `Y + B` and `Y + B + 1` are invertible. -/
def inTB (B Y : Nat) : Bool := inT0 Y && inT0 (Nat.xor Y B)

/-- Bases of the three representative spread sets (arXiv:2608.08478v2, Section 4):
the field class, class II and class III. -/
def spreadBasis : Nat → List Nat
  | 0 => [33439, 16862, 10743, 7658]
  | 1 => [11175, 33825, 58261, 5883]
  | _ => [9790, 21431, 33825, 14402]

/-- `X` lies in the representative spread set `k`. -/
def inS (k X : Nat) : Bool := inSpan X (spreadBasis k)

/-- Representatives of the five conjugacy classes of matrices `B` with `B` and `B + 1`
invertible. -/
def canonB : Nat → Nat
  | 0 => 4698
  | 1 => 4699
  | 2 => 4700
  | 3 => 4701
  | _ => 4713

/-- Certificate `(k, P)` that `X` is conjugate to `canonB k`: `P` is invertible and
`P * X = canonB k * P`. -/
def bnormOk (X : Nat) (c : Nat × Nat) : Bool :=
  Nat.blt c.1 5 && isInv c.2 && eqN (mm c.2 X) (mm (canonB c.1) c.2)

/-- Certificate `(Q, r)` that `C` is conjugate to the representative `r` by an invertible `Q`
commuting with `B`: `Q * B = B * Q` and `Q * C = r * Q`. -/
def cnormOk (B : Nat) (reps : List Nat) (C : Nat) (c : Nat × Nat) : Bool :=
  isInv c.1 && eqN (mm c.1 B) (mm B c.1) && eqN (mm c.1 C) (mm c.2 c.1) && memN c.2 reps

/-- Certificate `(D, P, Q, k)` that `P * X * Q` lies in the representative spread set `k` for
`X = 1, B, C, D`, with `P` and `Q` invertible. -/
def lrOk (B C D : Nat) (c : Nat × Nat × Nat × Nat) : Bool :=
  eqN D c.1 && isInv c.2.1 && isInv c.2.2.1 && Nat.blt c.2.2.2 3 &&
  inS c.2.2.2 (mm c.2.1 c.2.2.1) && inS c.2.2.2 (mm (mm c.2.1 B) c.2.2.1) &&
  inS c.2.2.2 (mm (mm c.2.1 C) c.2.2.1) && inS c.2.2.2 (mm (mm c.2.1 D) c.2.2.1)

/-- Every `D` in `TB` with `D ≠ C` and `C + D` in `T_B` carries a certificate, in order. -/
def pairsOk (B : Nat) (TB : List Nat) (C : Nat) (certs : List (Nat × Nat × Nat × Nat)) : Bool :=
  allZip (lrOk B C) (TB.filter (fun D => !eqN D C && inTB B (Nat.xor C D))) certs

/-- The members of `us` are Frobenius-orthogonal to the representative spread set `k`. -/
def ubOk (k : Nat) (us : List Nat) : Bool :=
  us.all fun u => (spreadBasis k).all fun s => eqN (dot u s) 0

/-- `ms` is dual to `ss` under the Frobenius product: `⟨ms[j], ss[i]⟩ = δ i j`. -/
def dualOk : List Nat → List Nat → Bool
  | [s0, s1, s2, s3], [m0, m1, m2, m3] =>
    eqN (dot m0 s0) 1 && eqN (dot m0 s1) 0 && eqN (dot m0 s2) 0 && eqN (dot m0 s3) 0 &&
    eqN (dot m1 s0) 0 && eqN (dot m1 s1) 1 && eqN (dot m1 s2) 0 && eqN (dot m1 s3) 0 &&
    eqN (dot m2 s0) 0 && eqN (dot m2 s1) 0 && eqN (dot m2 s2) 1 && eqN (dot m2 s3) 0 &&
    eqN (dot m3 s0) 0 && eqN (dot m3 s1) 0 && eqN (dot m3 s2) 0 && eqN (dot m3 s3) 1
  | _, _ => false

/-! ### The good-functional filter -/

/-- A plane of `𝔽₂ ^ 4` with basis `n1, n2`, and four coordinate vectors `v1, …, v4` (numbers
below `2 ^ 12`, selecting members of a 12-element list of matrices). -/
structure VEntry where
  n1 : Nat
  n2 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat

/-- `n1, n2` are distinct nonzero vectors, the four selected matrices are linearly independent,
and each of them kills `n1` and `n2`. -/
def VEntry.ok (Ub : List Nat) (e : VEntry) : Bool :=
  nz e.n1 && nz e.n2 && !eqN e.n1 e.n2 && Nat.blt e.n1 16 && Nat.blt e.n2 16 &&
  kills (xorSel Ub e.v1) e.n1 && kills (xorSel Ub e.v1) e.n2 &&
  kills (xorSel Ub e.v2) e.n1 && kills (xorSel Ub e.v2) e.n2 &&
  kills (xorSel Ub e.v3) e.n1 && kills (xorSel Ub e.v3) e.n2 &&
  kills (xorSel Ub e.v4) e.n1 && kills (xorSel Ub e.v4) e.n2 &&
  inv4 (xorSel Ub e.v1) (xorSel Ub e.v2) (xorSel Ub e.v3) (xorSel Ub e.v4)

/-- The functional `phi` (a number below `2 ^ 12`, acting on coordinate vectors by the parity of
the AND) vanishes on none of the entries: on each, some `v i` has value `1`. -/
def good (V : List VEntry) (phi : Nat) : Bool :=
  V.all fun e => eqN (par16 (Nat.land phi e.v1)) 1 || eqN (par16 (Nat.land phi e.v2)) 1 ||
    eqN (par16 (Nat.land phi e.v3)) 1 || eqN (par16 (Nat.land phi e.v4)) 1

/-- The good functionals among `1, …, n`, in descending order. -/
def goodUpTo (V : List VEntry) : Nat → List Nat
  | 0 => []
  | n + 1 => bif good V (n + 1) then (n + 1) :: goodUpTo V n else goodUpTo V n

/-- No two members of `G` have their XOR in `G`. -/
def noPair (G : List Nat) : Bool :=
  G.all fun p => G.all fun q => !memN (Nat.xor p q) G

/-- The ordered pairs `(p, q)` of members of `G` whose XOR is in `G`. -/
def validPairs (G : List Nat) : List (Nat × Nat) :=
  G.flatMap fun p => (G.filter fun q => memN (Nat.xor p q) G).map fun q => (p, q)

/-! ### Refutation certificates for the kernel-lift constraints

A linear form over `𝔽₂` in variables `0, 1, …` is a bitmask. A system is a list of equations
`(form, rhs)`, kept sorted by form in descending order with distinct leading bits. A clause
`(a, b)` means "form `a` has value `1` or form `b` has value `1`". -/

/-- A system of linear equations `(form, rhs)`. -/
abbrev Sys := List (Nat × Nat)

/-- Reduce the equation `f = r` by the system. -/
def red : Sys → Nat → Nat → Nat × Nat
  | [], f, r => (f, r)
  | (m, rr) :: s, f, r =>
    bif Nat.blt (Nat.xor f m) f then red s (Nat.xor f m) (Nat.xor r rr) else red s f r

/-- Insert a reduced equation, keeping the forms in descending order. -/
def ins : Sys → Nat → Nat → Sys
  | [], f, r => [(f, r)]
  | (m, rr) :: s, f, r => bif Nat.blt f m then (m, rr) :: ins s f r else (f, r) :: (m, rr) :: s

/-- Add a reduced equation; `none` when it reads `0 = 1`. -/
def addAux (s : Sys) (p : Nat × Nat) : Option Sys :=
  bif eqN p.1 0 then (bif eqN p.2 0 then some s else none) else some (ins s p.1 p.2)

/-- Add the equation `f = r` to the system; `none` when the result is inconsistent. -/
def add (s : Sys) (f r : Nat) : Option Sys := addAux s (red s f r)

/-- The system forces the form `f` to have value `0`. -/
def det0 (s : Sys) (f : Nat) : Bool :=
  match red s f 0 with
  | (f', r') => eqN f' 0 && eqN r' 0

/-- Continue with `k` on a consistent system; an inconsistent one closes the branch. -/
def afterAdd (k : Sys → Option Nat) (st : Nat) : Option Sys → Option Nat
  | none => some st
  | some s => k s

/-- Replay a refutation from the token stream `st` (one token per byte, low byte first) and
return the unread remainder, or `none` if a step does not check.

* token `t < 120`: unit propagation on clause `t`, one of whose forms is forced to `0`;
* token `120` then `c`: conflict, both forms of clause `c` are forced to `0`;
* token `121` then `c`: branch on clause `c = (a, b)` into `a = 1` and `a = 0, b = 1`. -/
def node (cl : List (Nat × Nat)) : Nat → Sys → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, s, st =>
    let t := Nat.land st 255
    let st' := Nat.shiftRight st 8
    bif Nat.blt t 120 then
      match cl[t]? with
      | none => none
      | some c =>
        bif det0 s c.1 then afterAdd (fun s' => node cl fuel s' st') st' (add s c.2 1)
        else bif det0 s c.2 then afterAdd (fun s' => node cl fuel s' st') st' (add s c.1 1)
        else none
    else bif eqN t 120 then
      match cl[Nat.land st' 255]? with
      | none => none
      | some c => bif det0 s c.1 && det0 s c.2 then some (Nat.shiftRight st' 8) else none
    else bif eqN t 121 then
      match cl[Nat.land st' 255]? with
      | none => none
      | some c =>
        let st2 := Nat.shiftRight st' 8
        match afterAdd (fun sl => node cl fuel sl st2) st2 (add s c.1 1) with
        | none => none
        | some st3 =>
          afterAdd (fun sr => node cl fuel sr st3) st3
            ((add s c.1 0).bind (fun s0 => add s0 c.2 1))
    else none

/-- The token stream `cert` refutes the clause set `cl`. -/
def refutes (cl : List (Nat × Nat)) (fuel cert : Nat) : Bool :=
  match node cl fuel [] cert with
  | some r => eqN r 0
  | none => false

/-- The linear form `∑ b j, e_b n_j x_{4 b + j}` over `b < k`. -/
def formAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, e, n =>
    Nat.xor (Nat.mul (Nat.land e 1) n) (Nat.shiftLeft (formAux k (Nat.shiftRight e 1) n) 4)

/-- The linear form `∑ b j, e_b n_j x_{4 b + j}` over `b < 10`, `j < 4`: the product of the top
row of the codeword selected by `e` with the vector `n`, in terms of the top rows `x` of ten
codewords. -/
def form (e n : Nat) : Nat := formAux 10 e (Nat.land n 15)

/-- Witness `(e, n1, n2)` for a clause: the matrix selected by `e` from `Kb` is nonzero and kills
the distinct nonzero vectors `n1, n2`. -/
def witOk (Kb : List Nat) (w : Nat × Nat × Nat) : Bool :=
  nz (xorSel Kb w.1) && kills (xorSel Kb w.1) w.2.1 && kills (xorSel Kb w.1) w.2.2 &&
  nz w.2.1 && nz w.2.2 && !eqN w.2.1 w.2.2 && Nat.blt w.2.1 16 && Nat.blt w.2.2 16

/-- The clauses of a list of witnesses. -/
def clausesOf (wit : List (Nat × Nat × Nat)) : List (Nat × Nat) :=
  wit.map fun w => (form w.1 w.2.1, form w.1 w.2.2)

/-- `Kb` is a list of at most ten matrix codes (numbers below `2 ^ 16`), the witnesses are valid
for it, and `cert` refutes their clauses. -/
def satOk (Kb : List Nat) (wit : List (Nat × Nat × Nat)) (fuel cert : Nat) : Bool :=
  Nat.ble Kb.length 10 && (Kb.all fun k => Nat.blt k 65536) && wit.all (witOk Kb) &&
  refutes (clausesOf wit) fuel cert

/-- Transport certificate `(rep, A, B, cs)` for the pair of functionals `pq`: `A` and `B` are
invertible, and for each matrix `k` of `Kb rep` the coordinate vector `c` in `cs` satisfies
`xorSel Ub c = A * k * B` and is killed by both functionals. -/
def trOk (Ub : List Nat) (Kb : Nat → List Nat) (pq : Nat × Nat)
    (t : Nat × Nat × Nat × List Nat) : Bool :=
  isInv t.2.1 && isInv t.2.2.1 &&
  allZip (fun k c => eqN (xorSel Ub c) (mm (mm t.2.1 k) t.2.2.1) &&
    eqN (par16 (Nat.land pq.1 c)) 0 && eqN (par16 (Nat.land pq.2 c)) 0) (Kb t.1) t.2.2.2

/-! ### Binary `5 × 6` matrices: rank at least three -/

/-- Entry `(i, j)` of a `5 × 6` matrix code. -/
def bit56 (x i j : Nat) : Nat := bitAt x (6 * i + j)

/-- The `3 × 3` minor of `x` on rows `r1, r2, r3` and columns `c1, c2, c3` is nonzero. The
minor is packed in `m`, three bits per index: `r1, r2, r3, c1, c2, c3` from the low end. -/
def minor3 (x m : Nat) : Bool :=
  let r1 := Nat.land m 7
  let r2 := Nat.land (Nat.shiftRight m 3) 7
  let r3 := Nat.land (Nat.shiftRight m 6) 7
  let c1 := Nat.land (Nat.shiftRight m 9) 7
  let c2 := Nat.land (Nat.shiftRight m 12) 7
  let c3 := Nat.land (Nat.shiftRight m 15) 7
  Nat.blt r1 5 && Nat.blt r2 5 && Nat.blt r3 5 && Nat.blt c1 6 && Nat.blt c2 6 && Nat.blt c3 6 &&
  eqN (Nat.xor
    (Nat.xor (Nat.xor (Nat.land (bit56 x r1 c1) (Nat.land (bit56 x r2 c2) (bit56 x r3 c3)))
        (Nat.land (bit56 x r1 c1) (Nat.land (bit56 x r2 c3) (bit56 x r3 c2))))
      (Nat.xor (Nat.land (bit56 x r1 c2) (Nat.land (bit56 x r2 c1) (bit56 x r3 c3)))
        (Nat.land (bit56 x r1 c2) (Nat.land (bit56 x r2 c3) (bit56 x r3 c1)))))
    (Nat.xor (Nat.land (bit56 x r1 c3) (Nat.land (bit56 x r2 c1) (bit56 x r3 c2)))
      (Nat.land (bit56 x r1 c3) (Nat.land (bit56 x r2 c2) (bit56 x r3 c1))))) 1

/-- Each matrix `xorSel gens n`, for `n = start, start + 1, …`, has the nonzero `3 × 3` minor
listed for it. -/
def minorsOk (gens : List Nat) : Nat → List Nat → Bool
  | _, [] => true
  | n, m :: ms => minor3 (xorSel gens n) m && minorsOk gens (n + 1) ms

end CounterexampleEtzion
