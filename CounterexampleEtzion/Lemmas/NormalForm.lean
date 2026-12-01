module

public import CounterexampleEtzion.Lemmas.Dual
public import CounterexampleEtzion.Lemmas.ClassSound
public import CounterexampleEtzion.Lemmas.Cert.Filter

@[expose] public section

/-!
# Normal form of a twelve-dimensional code

A code of dimension `12` is equivalent to one whose bottom blocks include the twelve matrices
`Cert.ub k` of one of the three classes (arXiv:2608.08478v2, Lemma 1, Lemma 3 and the invariance
under left-right equivalence).
-/

namespace CounterexampleEtzion

theorem normal_form {C : Submodule (ZMod 2) Mat56} (hC : IsCode C)
    (hdim : Module.finrank (ZMod 2) C = 12) :
    ∃ k, k < 3 ∧ ∃ C' : Submodule (ZMod 2) Mat56, IsCode C' ∧
      ∀ u ∈ Cert.ub k, ∃ X ∈ C', bottom X = toMat 4 4 u := by
  sorry

end CounterexampleEtzion
