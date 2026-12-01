module

public import CounterexampleEtzion.Defs

public section

/-!
# Supporting proof development

The pieces of `main_result` and the deduction of `etzionSilberstein_false` from them.

The two computational halves, `lower_bound` (an explicit dimension-11 code, arXiv:2608.08478v2,
Section 6) and `upper_bound` (no dimension-12 code, Sections 3–5), are still open (`sorry`);
everything else here is proved.
-/

namespace CounterexampleEtzion

/-- `E = (5, 5, 5, 5, 1, 1)` is a `5`-row Ferrers diagram. -/
theorem isFerrersDiagram_diagramE : IsFerrersDiagram 5 diagramE := by
  refine ⟨?_, by decide, ⟨0, rfl⟩⟩
  intro a b h
  revert a b
  decide

/-- The Etzion–Silberstein bound of `E` at distance `3` is `12` (all three cuts equal `12`). -/
theorem esBound_diagramE : esBound diagramE 3 = 12 := by
  apply le_antisymm
  · exact (ciInf_le (OrderBot.bddBelow _) 0).trans (by decide)
  · exact le_ciInf (by decide)

/-- **Lower bound** (paper, Section 6): an explicit binary code of dimension `11`. -/
theorem lower_bound :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 6) (ZMod 2)),
      (∀ M ∈ C, SupportedOn diagramE M) ∧ MinRankAtLeast C 3 ∧
        Module.finrank (ZMod 2) C = 11 := by
  sorry

/-- **Upper bound** (paper, Theorem 1): no binary code supported on `E` with minimum rank
distance `3` has dimension `12` or more. -/
theorem upper_bound (C : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 6) (ZMod 2)))
    (hC : ∀ M ∈ C, SupportedOn diagramE M) (hd : MinRankAtLeast C 3) :
    Module.finrank (ZMod 2) C ≤ 11 := by
  sorry

/-- The conjecture fails at `(𝔽₂, E, 3)`: the bound is `12` but every code has dimension `≤ 11`. -/
theorem not_etzionSilbersteinConjecture : ¬ EtzionSilbersteinConjecture := by
  intro h
  obtain ⟨C, hC, hd, hdim⟩ :=
    h (ZMod 2) 5 6 diagramE isFerrersDiagram_diagramE 3 (by norm_num)
  have := upper_bound C hC hd
  rw [hdim, esBound_diagramE] at this
  omega

/-- Non-vacuity of the upper-bound clause of `main_result`: its hypotheses are satisfiable
(by the zero code). -/
theorem upper_bound_hypotheses_satisfiable :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 6) (ZMod 2)),
      (∀ M ∈ C, SupportedOn diagramE M) ∧ MinRankAtLeast C 3 := by
  refine ⟨⊥, fun M hM => ?_, fun M hM h0 => ?_⟩
  · rw [Submodule.mem_bot] at hM
    subst hM
    intro i j _
    rfl
  · exact absurd ((Submodule.mem_bot _).1 hM) h0

/-- Non-vacuity of `EtzionSilbersteinConjecture`'s hypotheses: they hold for `(𝔽₂, E, 3)`. -/
theorem conjecture_hypotheses_satisfiable :
    ∃ (m n : ℕ) (c : Fin n → ℕ) (d : ℕ), IsFerrersDiagram m c ∧ 1 ≤ d :=
  ⟨5, 6, diagramE, 3, isFerrersDiagram_diagramE, by norm_num⟩

end CounterexampleEtzion
