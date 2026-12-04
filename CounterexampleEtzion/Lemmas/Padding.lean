module

public import CounterexampleEtzion.Lemmas.RankFacts

@[expose] public section

/-!
# Two presentations of one diagram

Column heights that agree after extension by zeros (extra empty columns on the right, and any
number of rows that fits) have the same bound and carry codes of the same dimensions.
-/

namespace CounterexampleEtzion

/-- Column heights extended by zero beyond the last column. -/
def colHeight {n : ℕ} (c : Fin n → ℕ) (j : ℕ) : ℕ := if h : j < n then c ⟨j, h⟩ else 0

/-- Two column-height lists that agree after extension by zeros have the same bound. -/
theorem esBound_eq_of_colHeight_eq {n₁ n₂ : ℕ} (c₁ : Fin n₁ → ℕ) (c₂ : Fin n₂ → ℕ)
    (h : ∀ j, colHeight c₁ j = colHeight c₂ j) (d : ℕ) : esBound c₁ d = esBound c₂ d := by
  sorry

/-- Two presentations of the same diagram (possibly with extra zero columns and extra rows)
carry codes of the same dimensions. Only the target needs enough rows. -/
theorem codeDimensions_subset_of_colHeight_eq (F : Type*) [Field F] {m₁ n₁ m₂ n₂ : ℕ}
    (c₁ : Fin n₁ → ℕ) (c₂ : Fin n₂ → ℕ) (h : ∀ j, colHeight c₁ j = colHeight c₂ j)
    (h₂ : ∀ j, c₂ j ≤ m₂) (d : ℕ) :
    codeDimensions F m₁ c₁ d ⊆ codeDimensions F m₂ c₂ d := by
  sorry

end CounterexampleEtzion
