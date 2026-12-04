module

public import CounterexampleEtzion.Lemmas.ESBound

@[expose] public section

/-!
# Row-cone propagation (arXiv:2608.08478v2, Proposition 9)

The row cone keeps the bound, and the code dimensions on `𝖱(𝒟)` at distance `d + 1` are
exactly those on `𝒟` at distance `d`: delete the top row one way (`dropTop`), lift with an
injective map into `F^b` the other way (`liftMatrix`), using `finrank_le_esBound_of_code`
for `a ≤ b`.
-/

namespace CounterexampleEtzion

theorem esBound_rowCone_eq {n : ℕ} (c : Fin n → ℕ) (d b : ℕ) (hd : 1 ≤ d)
    (hb : b = esBound c d) (hb0 : 0 < b) :
    esBound (rowCone c b) (d + 1) = b := by
  sorry

theorem codeDimensions_rowCone (F : Type*) [Field F] (m : ℕ) {n : ℕ} (c : Fin n → ℕ)
    (d b : ℕ) (hd : 1 ≤ d) (hb : b = esBound c d) (hb0 : 0 < b) :
    codeDimensions F (m + 1) (rowCone c b) (d + 1) = codeDimensions F m c d := by
  sorry

end CounterexampleEtzion
