module

public import CounterexampleEtzion.Lemmas.Checkers

@[expose] public section

/-!
# The exact-rank checker

A matrix over `𝔽₂` with code `x` (bit `n * i + j` is the entry in row `i`, column `j`, as in
`toMat`) has rank `|S|` when the rows in `S` are independent (every nonempty XOR of them is
nonzero) and every row is an XOR of rows in `S`. `rankOk` checks both; `ranksOf` runs it over
consecutive codewords `xorSel gens k, xorSel gens (k + 1), …` of a code, one certificate each,
and returns the certified ranks. Soundness is in `Lemmas/RankCert.lean`.
-/

namespace CounterexampleEtzion

/-- The `m` rows of the code `x` of an `m × n` matrix, as `n`-bit integers. -/
def rowsOf (x m n : Nat) : List Nat :=
  (List.range m).map fun i => Nat.land (Nat.shiftRight x (n * i)) (2 ^ n - 1)

/-- The entries of a list at the positions set in the bit mask `S`. -/
def selRows : List Nat → Nat → List Nat
  | [], _ => []
  | r :: rs, S =>
    if Nat.land S 1 = 1 then r :: selRows rs (Nat.shiftRight S 1) else selRows rs (Nat.shiftRight S 1)

/-- Every XOR `xorSel b c` with `1 ≤ c ≤ k` is nonzero. -/
def allNZ (b : List Nat) : Nat → Bool
  | 0 => true
  | c + 1 => nz (xorSel b (c + 1)) && allNZ b c

/-- The rows of `x` selected by `S` are independent and span every row of `x`. -/
def rankOk (x m n S : Nat) : Bool :=
  let rs := rowsOf x m n
  let b := selRows rs S
  allNZ b (2 ^ b.length - 1) && rs.all fun v => inSpan v b

/-- Check the certificates `certs` against the codewords `xorSel gens k, xorSel gens (k + 1), …`
and return their certified ranks, or `none` if a certificate fails. -/
def ranksOf (gens : List Nat) (m n : Nat) : Nat → List Nat → Option (List Nat)
  | _, [] => some []
  | k, S :: ss =>
    if rankOk (xorSel gens k) m n S then
      (ranksOf gens m n (k + 1) ss).map fun l => (selRows (rowsOf (xorSel gens k) m n) S).length :: l
    else none

end CounterexampleEtzion
