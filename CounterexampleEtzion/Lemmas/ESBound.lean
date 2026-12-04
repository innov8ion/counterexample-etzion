module

public import CounterexampleEtzion.Lemmas.RankFacts

@[expose] public section

/-!
# The Etzion–Silberstein bound

[Etzion–Silberstein 2009, Theorem 1], cited in arXiv:2608.08478v2, Section 2. For `j < d`,
restricting a code to the positions left after deleting the first `j` columns and the first
`d - 1 - j` rows is injective, since a matrix vanishing there has rank at most `d - 1`; and
those positions number at most `esCut c d j`.
-/

namespace CounterexampleEtzion

/-- The Etzion–Silberstein bound, over any field and for any column heights. -/
theorem finrank_le_esBound_of_code (F : Type*) [Field F] {m n : ℕ} (c : Fin n → ℕ) {d : ℕ}
    (hd : 1 ≤ d) (C : Submodule F (Matrix (Fin m) (Fin n) F))
    (hsupp : ∀ M ∈ C, SupportedOn c M) (hrank : MinRankAtLeast C d) :
    Module.finrank F C ≤ esBound c d := by
  sorry

end CounterexampleEtzion
