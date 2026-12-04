module

public import CounterexampleEtzion.Lemmas.Reduction
public import CounterexampleEtzion.Lemmas.Padding

@[expose] public section

/-!
# The diagrams the paper calls irreducible (arXiv:2608.08478v2, Introduction, Remarks 7 and 8)

For `E_n = (n - 1, …, n - 1, 1, 1)` with `n ≥ 4` and for the transposed diagram `(6, 4, 4, 4, 4)`,
all three cuts at distance `3` equal the bound. Each cell that can be removed lowers one of them,
and each cell that can be added leaves one of them unchanged, so no one-cell change satisfies
`IsReducible`. The proofs are direct from the definition; the classification of irreducible pairs
at `d = 3` (arXiv:2604.27868v1, Theorem 6.1) is not formalized.
-/

namespace CounterexampleEtzion

/-! ### The family `E_n` -/

theorem diagramEn_four : diagramEn 4 = diagramE4 := by
  sorry

theorem diagramEn_five : diagramEn 5 = diagramE5 := by
  sorry

theorem diagramEn_six : diagramEn 6 = diagramE := by
  sorry

/-- `E_{m+4}` is a Ferrers diagram with `m + 3` rows. -/
theorem isFerrersDiagram_diagramEn (m : ℕ) : IsFerrersDiagram (m + 3) (diagramEn (m + 4)) := by
  sorry

/-- `(E_{m+4}, 3)` is irreducible. -/
theorem not_isReducible_diagramEn (m : ℕ) : ¬ IsReducible (diagramEn (m + 4)) 3 := by
  sorry

/-! ### The transposed diagram `F_6 = (6, 4, 4, 4, 4)` -/

theorem conjugateDiagram_diagramE : conjugateDiagram 5 diagramE = ![6, 4, 4, 4, 4] := by
  sorry

theorem isFerrersDiagram_transpose : IsFerrersDiagram 6 (![6, 4, 4, 4, 4] : Fin 5 → ℕ) := by
  sorry

/-- `(F_6, 3)` is irreducible. -/
theorem not_isReducible_transpose : ¬ IsReducible (![6, 4, 4, 4, 4] : Fin 5 → ℕ) 3 := by
  sorry

end CounterexampleEtzion
