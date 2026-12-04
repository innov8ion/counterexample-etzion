module

public import Mathlib
public import CounterexampleEtzion.Defs
public import CounterexampleEtzion.Lemmas.RankFacts
public import CounterexampleEtzion.Lemmas.Family

@[expose] public section

/-!
# The recursive codes after Corollary 10

`genFamily (t + 1) i` is the row-cone lift of `genFamily t i` by the standard vector `e_i` in the
twelve new columns, so the codeword with coefficients `x ≠ 0` at stage `t + 1` is the lift of the
codeword with the same coefficients at stage `t` by a nonzero vector, and its rank is one more
(`Lemmas/RankFacts.lean`). By induction from `codeE`, every stage has dimension `11` and the rank
distribution of `codeE` shifted by `t`.
-/

namespace CounterexampleEtzion

/-- Corollary 10's codes, from the distribution of `codeE` (the case `t = 0`). -/
theorem codeFamily_rank_distribution_of_base
    (hbase : (∀ M ∈ codeE, SupportedOn diagramE M) ∧ Module.finrank (ZMod 2) codeE = 11 ∧
      rankCount codeE 0 = 1 ∧ rankCount codeE 3 = 605 ∧ rankCount codeE 4 = 1098 ∧
      rankCount codeE 5 = 344) (t : ℕ) :
    (∀ M ∈ codeFamily t, SupportedOn (diagramFamily t) M) ∧
      Module.finrank (ZMod 2) (codeFamily t) = 11 ∧
      rankCount (codeFamily t) 0 = 1 ∧ rankCount (codeFamily t) (t + 3) = 605 ∧
      rankCount (codeFamily t) (t + 4) = 1098 ∧ rankCount (codeFamily t) (t + 5) = 344 := by
  sorry

end CounterexampleEtzion
