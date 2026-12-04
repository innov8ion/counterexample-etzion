module

public import CounterexampleEtzion.Lemmas.RankCert
public import CounterexampleEtzion.Lemmas.Cert.Rank
public import CounterexampleEtzion.Lemmas.FamilyCodes

@[expose] public section

/-!
# The rank distributions of arXiv:2608.08478v2

`codeE` and `codeE5` are the spans of the matrices with codes `Cert.rankEGens` and
`Cert.rankE5Gens`; the kernel-checked certificates of `Lemmas/Cert/Rank.lean` give their exact
rank counts through `span_of_ranksOf`. The recursive codes follow from `codeE` by
`codeFamily_rank_distribution_of_base`.
-/

namespace CounterexampleEtzion

/-- Section 6: the rank distribution `0^1 3^605 4^1098 5^344` of `codeE`. -/
theorem rank_distribution_codeE :
    (∀ M ∈ codeE, SupportedOn diagramE M) ∧ Module.finrank (ZMod 2) codeE = 11 ∧
      rankCount codeE 0 = 1 ∧ rankCount codeE 3 = 605 ∧ rankCount codeE 4 = 1098 ∧
      rankCount codeE 5 = 344 := by
  sorry

/-- After Corollary 10: the rank distribution of `codeFamily t`. -/
theorem rank_distribution_codeFamily (t : ℕ) :
    (∀ M ∈ codeFamily t, SupportedOn (diagramFamily t) M) ∧
      Module.finrank (ZMod 2) (codeFamily t) = 11 ∧
      rankCount (codeFamily t) 0 = 1 ∧ rankCount (codeFamily t) (t + 3) = 605 ∧
      rankCount (codeFamily t) (t + 4) = 1098 ∧ rankCount (codeFamily t) (t + 5) = 344 :=
  codeFamily_rank_distribution_of_base rank_distribution_codeE t

/-- Remark 8: the rank distribution `0^1 3^57 4^6` of `codeE5`. -/
theorem rank_distribution_codeE5 :
    (∀ M ∈ codeE5, SupportedOn diagramE5 M) ∧ Module.finrank (ZMod 2) codeE5 = 6 ∧
      rankCount codeE5 0 = 1 ∧ rankCount codeE5 3 = 57 ∧ rankCount codeE5 4 = 6 := by
  sorry

end CounterexampleEtzion
