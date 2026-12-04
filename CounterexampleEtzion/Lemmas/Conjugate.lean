module

public import Mathlib
public import CounterexampleEtzion.Defs

@[expose] public section

/-!
# The transposed (conjugate) diagram

For nonincreasing heights, `i < conj r ↔ r < c i`, so transposition maps codes supported on
`c` to codes supported on `conjugateDiagram m c` and back, keeping rank; and the cuts satisfy
`esCut (conj) d (d - 1 - j) = esCut c d j`, so the bounds agree.
-/

namespace CounterexampleEtzion

theorem lt_conjugateDiagram_iff {n m : ℕ} {c : Fin n → ℕ} (hc : Antitone c) (r : Fin m)
    (i : Fin n) : (i : ℕ) < conjugateDiagram m c r ↔ (r : ℕ) < c i := by
  sorry

theorem esBound_conjugateDiagram {n m : ℕ} (c : Fin n → ℕ) (hc : Antitone c)
    (hcm : ∀ i, c i ≤ m) (d : ℕ) : esBound (conjugateDiagram m c) d = esBound c d := by
  sorry

theorem codeDimensions_conjugateDiagram (F : Type*) [Field F] {n m : ℕ} (c : Fin n → ℕ)
    (hc : Antitone c) (d : ℕ) :
    codeDimensions F n (conjugateDiagram m c) d = codeDimensions F m c d := by
  sorry

theorem isFerrersDiagram_conjugateDiagram {n m : ℕ} {c : Fin n → ℕ}
    (h : IsFerrersDiagram m c) : IsFerrersDiagram n (conjugateDiagram m c) := by
  sorry

end CounterexampleEtzion
