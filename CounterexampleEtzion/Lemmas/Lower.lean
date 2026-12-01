module

public import CounterexampleEtzion.Lemmas.CheckersSpec
public import CounterexampleEtzion.Lemmas.Codes
public import CounterexampleEtzion.Lemmas.Cert.Lower

@[expose] public section

/-!
# The dimension-11 code

The span of the eleven generators of arXiv:2608.08478v2, Section 6, is supported on `E`, has
dimension `11`, and each of its `2047` nonzero members has a nonzero `3 × 3` minor.
-/

namespace CounterexampleEtzion

/-- `minor3` certifies rank at least three. -/
theorem rank_ge_three_of_minor3 {x m : ℕ} (h : minor3 x m = true) : 3 ≤ (toMat 5 6 x).rank := by
  sorry

theorem lower_bound_code :
    ∃ C : Submodule (ZMod 2) Mat56,
      (∀ M ∈ C, SupportedOn diagramE M) ∧ MinRankAtLeast C 3 ∧
        Module.finrank (ZMod 2) C = 11 := by
  sorry

end CounterexampleEtzion
