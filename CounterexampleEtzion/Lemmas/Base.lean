module

public import CounterexampleEtzion.Lemmas.Lower
public import CounterexampleEtzion.Lemmas.NormalForm
public import CounterexampleEtzion.Lemmas.Core

@[expose] public section

/-!
# The base case `t = 0`

Version 1's result for `E = (5, 5, 5, 5, 1, 1)` at distance `3`, restated through
`codeDimensions`: the binary optimum is `11`.
-/

namespace CounterexampleEtzion

theorem isGreatest_codeDimensions_diagramE :
    IsGreatest (codeDimensions (ZMod 2) 5 diagramE 3) 11 := by
  sorry

end CounterexampleEtzion
