module

public import CounterexampleEtzion.Defs
public import CounterexampleEtzion.Lemmas.Lower
public import CounterexampleEtzion.Lemmas.NormalForm
public import CounterexampleEtzion.Lemmas.Core

public section

/-!
# Supporting proof development

The pieces of `main_result` and the deduction of `etzionSilberstein_false` from them.

* `lower_bound`: the explicit dimension-11 code (`Lemmas/Lower.lean`).
* `upper_bound`: a code of dimension at least `12` contains one of dimension `12`
  (`Lemmas/Codes.lean`), which is equivalent to a code in normal form (`Lemmas/NormalForm.lean`),
  and no code in normal form exists (`Lemmas/Core.lean`).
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
        Module.finrank (ZMod 2) C = 11 :=
  lower_bound_code

/-- **Upper bound** (paper, Theorem 1): no binary code supported on `E` with minimum rank
distance `3` has dimension `12` or more. -/
theorem upper_bound (C : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 6) (ZMod 2)))
    (hC : ∀ M ∈ C, SupportedOn diagramE M) (hd : MinRankAtLeast C 3) :
    Module.finrank (ZMod 2) C ≤ 11 := by
  by_contra hlt
  have h12 : 12 ≤ Module.finrank (ZMod 2) C := by omega
  obtain ⟨C₁, hle, hdim⟩ := exists_le_finrank_eq_twelve h12
  have hC₁ : IsCode C₁ := (IsCode.mk hC hd).mono hle
  obtain ⟨k, hk, C', hC', hu⟩ := normal_form hC₁ hdim
  exact core hk hC' hu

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

/-- Non-vacuity of `finrank_le_esBound`'s hypotheses: they hold for `(𝔽₂, E, 3)`, with the
code of `lower_bound`, of dimension `11`. -/
theorem finrank_le_esBound_hypotheses_satisfiable :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 6) (ZMod 2)),
      1 ≤ 3 ∧ (∀ M ∈ C, SupportedOn diagramE M) ∧ MinRankAtLeast C 3 := by
  obtain ⟨C, hsupp, hrank, _⟩ := lower_bound
  exact ⟨C, by norm_num, hsupp, hrank⟩

/-- Non-vacuity of the hypotheses of `rowCone_esBound` and `rowCone_isGreatest_iff`
(`1 ≤ d`, `b = esBound c d`, `0 < b`): they hold for `E`, `d = 3`, `b = 12`. -/
theorem rowCone_hypotheses_satisfiable :
    ∃ (n : ℕ) (c : Fin n → ℕ) (d b : ℕ), 1 ≤ d ∧ b = esBound c d ∧ 0 < b :=
  ⟨6, diagramE, 3, 12, by norm_num, esBound_diagramE.symm, by norm_num⟩

end CounterexampleEtzion
