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
  refine ⟨?_, ?_⟩
  · obtain ⟨C, h1, h2, h3⟩ := lower_bound_code
    exact ⟨C, h1, h2, h3⟩
  · rintro k ⟨C, hC, hd, rfl⟩
    by_contra hlt
    have h12 : 12 ≤ Module.finrank (ZMod 2) C := by omega
    obtain ⟨C₁, hle, hdim⟩ := exists_le_finrank_eq_twelve h12
    have hC₁ : IsCode C₁ := (IsCode.mk hC hd).mono hle
    obtain ⟨k, hk, C', hC', hu⟩ := normal_form hC₁ hdim
    exact core hk hC' hu

end CounterexampleEtzion
