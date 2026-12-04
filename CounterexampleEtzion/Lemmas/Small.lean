module

public import Mathlib
public import CounterexampleEtzion.Defs

@[expose] public section

/-!
# The smaller diagrams `E₄` and `E₅` (arXiv:2608.08478v2, Remark 8)

Explicit binary codes attaining the bounds `2` and `6` at distance `3`: for `E₄` the span of
the two matrices printed in Remark 8, and for `E₅` the code of the paper's verification
package. Each nonzero member has rank at least `3`.
-/

namespace CounterexampleEtzion

theorem isFerrersDiagram_diagramE4 : IsFerrersDiagram 3 diagramE4 := by
  sorry

theorem isFerrersDiagram_diagramE5 : IsFerrersDiagram 4 diagramE5 := by
  sorry

theorem esBound_diagramE4 : esBound diagramE4 3 = 2 := by
  sorry

theorem esBound_diagramE5 : esBound diagramE5 3 = 6 := by
  sorry

theorem exists_code_diagramE4 :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 4) (ZMod 2)),
      (∀ M ∈ C, SupportedOn diagramE4 M) ∧ MinRankAtLeast C 3 ∧
        Module.finrank (ZMod 2) C = 2 := by
  sorry

theorem exists_code_diagramE5 :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 5) (ZMod 2)),
      (∀ M ∈ C, SupportedOn diagramE5 M) ∧ MinRankAtLeast C 3 ∧
        Module.finrank (ZMod 2) C = 6 := by
  sorry

end CounterexampleEtzion
