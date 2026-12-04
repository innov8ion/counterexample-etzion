module

public import CounterexampleEtzion.Lemmas.RowCone
public import CounterexampleEtzion.Lemmas.Base

@[expose] public section

/-!
# The family `𝓔_t` (arXiv:2608.08478v2, Corollary 10)

`𝓔_(t+1)` is the row cone of `𝓔_t` with `b = 12`, up to the cast
`6 + 12 t + 12 = 6 + 12 (t + 1)`; induction from the base case `𝓔_0 = E`.
-/

namespace CounterexampleEtzion

theorem isFerrersDiagram_diagramFamily (t : ℕ) :
    IsFerrersDiagram (t + 5) (diagramFamily t) := by
  sorry

theorem esBound_diagramFamily (t : ℕ) : esBound (diagramFamily t) (t + 3) = 12 := by
  sorry

theorem isGreatest_codeDimensions_diagramFamily (t : ℕ) :
    IsGreatest (codeDimensions (ZMod 2) (t + 5) (diagramFamily t) (t + 3)) 11 := by
  sorry

end CounterexampleEtzion
