module

public import CounterexampleEtzion.Lemmas.Bits

@[expose] public section

/-!
# Mathlib meaning of the executable checkers

Each lemma links a Boolean checker of `Lemmas/Checkers.lean` to the Mathlib statement it decides.
Matrix codes are decoded with `toMat 4 4`, vectors with `toVec 4`.
-/

namespace CounterexampleEtzion

open Matrix

/-! ### Generic primitives -/

theorem nz_iff (x : ℕ) : nz x = true ↔ x ≠ 0 := by
  sorry

theorem eqN_iff (x y : ℕ) : eqN x y = true ↔ x = y := by
  sorry

theorem memN_iff (x : ℕ) (l : List ℕ) : memN x l = true ↔ x ∈ l := by
  sorry

theorem allZip_iff {α β : Type} (f : α → β → Bool) (l₁ : List α) (l₂ : List β) :
    allZip f l₁ l₂ = true ↔ List.Forall₂ (fun a b => f a b = true) l₁ l₂ := by
  sorry

theorem mem_scanDesc (p : ℕ → Bool) (base n x : ℕ) :
    x ∈ scanDesc p base n ↔ base ≤ x ∧ x < base + n ∧ p x = true := by
  sorry

theorem inSpan_iff (x : ℕ) (l : List ℕ) : inSpan x l = true ↔ ∃ c, x = xorSel l c := by
  sorry

/-- `inv4`: no nonzero selection of the four numbers XORs to zero. -/
theorem inv4_iff (a b c d : ℕ) :
    inv4 a b c d = true ↔ ∀ e, e < 16 → e ≠ 0 → xorSel [a, b, c, d] e ≠ 0 := by
  sorry

/-! ### Parity -/

theorem par4_le_one (x : ℕ) : par4 x ≤ 1 := by
  sorry

theorem par16_le_one (x : ℕ) : par16 x ≤ 1 := by
  sorry

theorem par4_cast (x : ℕ) : ((par4 x : ℕ) : ZMod 2) = ∑ i : Fin 4, bitF x i := by
  sorry

theorem par16_cast (x : ℕ) : ((par16 x : ℕ) : ZMod 2) = ∑ i : Fin 16, bitF x i := by
  sorry

/-! ### Binary `4 × 4` matrices -/

theorem toMat_idMask : toMat 4 4 idMask = 1 := by
  sorry

/-- `isInv` decides invertibility. -/
theorem isInv_iff (x : ℕ) : isInv x = true ↔ IsUnit (toMat 4 4 x) := by
  sorry

/-- `mm` is matrix multiplication. -/
theorem toMat_mm (a b : ℕ) : toMat 4 4 (mm a b) = toMat 4 4 a * toMat 4 4 b := by
  sorry

theorem mm_lt (a b : ℕ) : mm a b < 2 ^ 16 := by
  sorry

/-- `kills` decides `M *ᵥ n = 0`. -/
theorem kills_iff (M n : ℕ) : kills M n = true ↔ toMat 4 4 M *ᵥ toVec 4 n = 0 := by
  sorry

/-- `dot` is the Frobenius (trace) form. -/
theorem dot_cast (a b : ℕ) :
    ((dot a b : ℕ) : ZMod 2) = Matrix.trace (toMat 4 4 a * (toMat 4 4 b)ᵀ) := by
  sorry

theorem dot_le_one (a b : ℕ) : dot a b ≤ 1 := by
  sorry

end CounterexampleEtzion
