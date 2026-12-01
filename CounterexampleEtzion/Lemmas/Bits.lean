module

public import Mathlib
public import CounterexampleEtzion.Lemmas.Checkers

@[expose] public section

/-!
# Bitmask encodings and their Mathlib meaning

`bitF`, `toVec` and `toMat` decode a natural number into an element, a vector and a matrix over
`𝔽₂ = ZMod 2`; `ofVec` and `ofMat` encode back. `selSum` is the Mathlib counterpart of the
checker `xorSel`: the sum of the members of a list selected by the bits of a number.
-/

namespace CounterexampleEtzion

/-- Bit `i` of `x`, as an element of `𝔽₂`. -/
def bitF (x i : ℕ) : ZMod 2 := if x.testBit i then 1 else 0

/-- The vector of `𝔽₂ ^ n` with code `x`: entry `j` is bit `j`. -/
def toVec (n x : ℕ) : Fin n → ZMod 2 := fun j => bitF x j

/-- The `m × n` matrix over `𝔽₂` with code `x`: entry `(i, j)` is bit `n * i + j`. -/
def toMat (m n x : ℕ) : Matrix (Fin m) (Fin n) (ZMod 2) := Matrix.of fun i j => bitF x (n * i + j)

/-- The code of a vector. -/
def ofVec {n : ℕ} (v : Fin n → ZMod 2) : ℕ := ∑ j : Fin n, (v j).val * 2 ^ (j : ℕ)

/-- The code of a matrix. -/
def ofMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin n, (M i j).val * 2 ^ (n * (i : ℕ) + (j : ℕ))

/-- The sum of the members of `l` selected by the bits of `c` (bit `a` selects `l[a]`). -/
def selSum {M : Type*} [AddCommMonoid M] : List M → ℕ → M
  | [], _ => 0
  | x :: xs, c => (if c.testBit 0 then x else 0) + selSum xs (c / 2)

/-! ### Bits -/

theorem bitF_zero (i : ℕ) : bitF 0 i = 0 := by
  sorry

theorem bitF_xor (x y i : ℕ) : bitF (x ^^^ y) i = bitF x i + bitF y i := by
  sorry

theorem bitF_eq_one_iff (x i : ℕ) : bitF x i = 1 ↔ x.testBit i = true := by
  sorry

theorem bitF_eq_zero_iff (x i : ℕ) : bitF x i = 0 ↔ x.testBit i = false := by
  sorry

/-- `bitAt` is `bitF`. -/
theorem bitAt_cast (x i : ℕ) : ((bitAt x i : ℕ) : ZMod 2) = bitF x i := by
  sorry

theorem bitAt_le_one (x i : ℕ) : bitAt x i ≤ 1 := by
  sorry

/-- The checker's `Nat.xor` is `^^^`. -/
theorem natXor_eq (x y : ℕ) : Nat.xor x y = x ^^^ y := rfl

/-! ### Vectors -/

theorem toVec_zero (n : ℕ) : toVec n 0 = 0 := by
  sorry

theorem toVec_xor (n x y : ℕ) : toVec n (x ^^^ y) = toVec n x + toVec n y := by
  sorry

theorem toVec_ofVec {n : ℕ} (v : Fin n → ZMod 2) : toVec n (ofVec v) = v := by
  sorry

theorem ofVec_lt {n : ℕ} (v : Fin n → ZMod 2) : ofVec v < 2 ^ n := by
  sorry

theorem toVec_eq_zero_iff {n x : ℕ} (hx : x < 2 ^ n) : toVec n x = 0 ↔ x = 0 := by
  sorry

theorem toVec_inj {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) (h : toVec n x = toVec n y) :
    x = y := by
  sorry

/-! ### Matrices -/

theorem toMat_zero (m n : ℕ) : toMat m n 0 = 0 := by
  sorry

theorem toMat_xor (m n x y : ℕ) : toMat m n (x ^^^ y) = toMat m n x + toMat m n y := by
  sorry

theorem toMat_ofMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) : toMat m n (ofMat M) = M := by
  sorry

theorem ofMat_lt {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) : ofMat M < 2 ^ (m * n) := by
  sorry

theorem toMat_eq_zero_iff {m n x : ℕ} (hx : x < 2 ^ (m * n)) : toMat m n x = 0 ↔ x = 0 := by
  sorry

theorem toMat_inj {m n x y : ℕ} (hx : x < 2 ^ (m * n)) (hy : y < 2 ^ (m * n))
    (h : toMat m n x = toMat m n y) : x = y := by
  sorry

/-- A matrix code only matters through its low `m * n` bits. -/
theorem toMat_mod (m n x : ℕ) : toMat m n (x % 2 ^ (m * n)) = toMat m n x := by
  sorry

/-! ### Selected sums -/

section selSum

variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]

theorem selSum_zero (l : List M) : selSum l 0 = 0 := by
  sorry

theorem selSum_xor (l : List M) (c d : ℕ) : selSum l (c ^^^ d) = selSum l c + selSum l d := by
  sorry

theorem selSum_mem {S : Submodule (ZMod 2) M} {l : List M} (h : ∀ x ∈ l, x ∈ S) (c : ℕ) :
    selSum l c ∈ S := by
  sorry

theorem exists_selSum_of_mem_span {l : List M} {x : M}
    (h : x ∈ Submodule.span (ZMod 2) {y | y ∈ l}) : ∃ c, c < 2 ^ l.length ∧ x = selSum l c := by
  sorry

theorem map_selSum {N : Type*} [AddCommGroup N] [Module (ZMod 2) N] (f : M →ₗ[ZMod 2] N)
    (l : List M) (c : ℕ) : f (selSum l c) = selSum (l.map f) c := by
  sorry

/-- Only the low `l.length` bits of the selector matter. -/
theorem selSum_mod (l : List M) (c : ℕ) : selSum l (c % 2 ^ l.length) = selSum l c := by
  sorry

end selSum

/-- `xorSel` on matrix codes is `selSum` on matrices. -/
theorem toMat_xorSel (m n : ℕ) (l : List ℕ) (c : ℕ) :
    toMat m n (xorSel l c) = selSum (l.map (toMat m n)) c := by
  sorry

/-- `xorSel` in terms of `^^^`. -/
theorem xorSel_cons (b : ℕ) (bs : List ℕ) (c : ℕ) :
    xorSel (b :: bs) c = (if c.testBit 0 then b else 0) ^^^ xorSel bs (c / 2) := by
  sorry

theorem xorSel_lt {l : List ℕ} {k : ℕ} (h : ∀ x ∈ l, x < 2 ^ k) (c : ℕ) : xorSel l c < 2 ^ k := by
  sorry

end CounterexampleEtzion
