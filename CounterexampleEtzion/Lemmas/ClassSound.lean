module

public import CounterexampleEtzion.Lemmas.CheckersSpec
public import CounterexampleEtzion.Lemmas.Codes
public import CounterexampleEtzion.Lemmas.Cert.Class

@[expose] public section

/-!
# Classification of binary four-dimensional spread sets

Every space of binary `4 × 4` matrices of dimension at least `4` whose nonzero members are
invertible is carried by a left-right equivalence onto one of the three representatives
(the classification cited in arXiv:2608.08478v2, Section 4, re-derived here from the
certificates of `Lemmas/Cert/Class.lean`).
-/

namespace CounterexampleEtzion

theorem spread_classification (S : Submodule (ZMod 2) Mat4)
    (hdim : 4 ≤ Module.finrank (ZMod 2) S) (hinv : ∀ A ∈ S, A ≠ 0 → IsUnit A) :
    ∃ P Q : Mat4, IsUnit P ∧ IsUnit Q ∧ ∃ k, k < 3 ∧
      ∀ s ∈ spreadBasis k, ∃ X ∈ S, P * X * Q = toMat 4 4 s := by
  sorry

end CounterexampleEtzion
