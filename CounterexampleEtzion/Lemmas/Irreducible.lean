module

public import CounterexampleEtzion.Lemmas.Reduction
public import CounterexampleEtzion.Lemmas.Padding
public import CounterexampleEtzion.Lemmas.Family

@[expose] public section

/-!
# An irreducible failing pair for every distance (arXiv:2608.08478v2, Corollary 11)

Pad `𝓔_t` with empty columns, take a source among its ancestors (`Lemmas/Reduction.lean`), and
drop the empty columns of that source. The result is a Ferrers diagram with no incoming edge of
any order, and a bound-attaining code on it would be carried forward to `𝓔_t`.
-/

namespace CounterexampleEtzion

/-- Corollary 11, second sentence. -/
theorem exists_irreducible_not_attained (d : ℕ) (hd : 3 ≤ d) :
    ∃ (m n : ℕ) (c : Fin n → ℕ), IsFerrersDiagram m c ∧ ¬ IsReducible c d ∧
      ∀ k ∈ codeDimensions (ZMod 2) m c d, k < esBound c d := by
  sorry

end CounterexampleEtzion
