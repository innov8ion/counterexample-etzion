module

public import CounterexampleEtzion.Defs
public import CounterexampleEtzion.Lemmas.Lower
public import CounterexampleEtzion.Lemmas.NormalForm
public import CounterexampleEtzion.Lemmas.Core
public import CounterexampleEtzion.Lemmas.Family
public import CounterexampleEtzion.Lemmas.Conjugate
public import CounterexampleEtzion.Lemmas.Small
public import CounterexampleEtzion.Lemmas.RankDist
public import CounterexampleEtzion.Lemmas.Puncture
public import CounterexampleEtzion.Lemmas.Irreducible
public import CounterexampleEtzion.Lemmas.IrreducibleFamily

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

/-! ### Version 2 -/

/-- The Etzion–Silberstein bound, over any field and for any column heights. -/
theorem es_bound (F : Type*) [Field F] {m n : ℕ} (c : Fin n → ℕ) {d : ℕ}
    (hd : 1 ≤ d) (C : Submodule F (Matrix (Fin m) (Fin n) F))
    (hsupp : ∀ M ∈ C, SupportedOn c M) (hrank : MinRankAtLeast C d) :
    Module.finrank F C ≤ esBound c d :=
  finrank_le_esBound_of_code F c hd C hsupp hrank

/-- Proposition 9, the bound. -/
theorem rowCone_bound {n : ℕ} (c : Fin n → ℕ) (d b : ℕ) (hd : 1 ≤ d)
    (hb : b = esBound c d) (hb0 : 0 < b) :
    esBound (rowCone c b) (d + 1) = b :=
  esBound_rowCone_eq c d b hd hb hb0

/-- Proposition 9, the optimum. -/
theorem rowCone_optimum (F : Type*) [Field F] (m : ℕ) {n : ℕ} (c : Fin n → ℕ)
    (d b : ℕ) (hd : 1 ≤ d) (hb : b = esBound c d) (hb0 : 0 < b) (a : ℕ) :
    IsGreatest (codeDimensions F (m + 1) (rowCone c b) (d + 1)) a ↔
      IsGreatest (codeDimensions F m c d) a := by
  rw [codeDimensions_rowCone F m c d b hd hb hb0]

/-- Corollary 10. -/
theorem family_result (t : ℕ) :
    IsFerrersDiagram (t + 5) (diagramFamily t) ∧ esBound (diagramFamily t) (t + 3) = 12 ∧
      IsGreatest (codeDimensions (ZMod 2) (t + 5) (diagramFamily t) (t + 3)) 11 :=
  ⟨isFerrersDiagram_diagramFamily t, esBound_diagramFamily t,
    isGreatest_codeDimensions_diagramFamily t⟩

/-- Corollary 10, the transposed diagrams (and Remark 7 at `t = 0`). -/
theorem conjugate_family_result (t : ℕ) :
    IsFerrersDiagram (6 + 12 * t) (conjugateDiagram (t + 5) (diagramFamily t)) ∧
      esBound (conjugateDiagram (t + 5) (diagramFamily t)) (t + 3) = 12 ∧
      IsGreatest (codeDimensions (ZMod 2) (6 + 12 * t)
        (conjugateDiagram (t + 5) (diagramFamily t)) (t + 3)) 11 := by
  have hF := isFerrersDiagram_diagramFamily t
  refine ⟨isFerrersDiagram_conjugateDiagram hF, ?_, ?_⟩
  · rw [esBound_conjugateDiagram _ hF.1 (fun i => (hF.2.1 i).2)]
    exact esBound_diagramFamily t
  · rw [codeDimensions_conjugateDiagram _ _ hF.1]
    exact isGreatest_codeDimensions_diagramFamily t

/-- Corollary 11, first sentence, with the diagram `𝓔_(d-3)`. -/
theorem not_attained_every_distance (d : ℕ) (hd : 3 ≤ d) :
    ∃ (m n : ℕ) (c : Fin n → ℕ), IsFerrersDiagram m c ∧
      ∀ k ∈ codeDimensions (ZMod 2) m c d, k < esBound c d := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 3 := ⟨d - 3, by omega⟩
  refine ⟨t + 5, 6 + 12 * t, diagramFamily t, isFerrersDiagram_diagramFamily t, fun k hk => ?_⟩
  rw [esBound_diagramFamily]
  have := (isGreatest_codeDimensions_diagramFamily t).2 hk
  omega

/-- Remark 8: `E₄` and `E₅` attain their bounds. -/
theorem smaller_attain :
    IsFerrersDiagram 3 diagramE4 ∧ IsFerrersDiagram 4 diagramE5 ∧
    esBound diagramE4 3 = 2 ∧ IsGreatest (codeDimensions (ZMod 2) 3 diagramE4 3) 2 ∧
    esBound diagramE5 3 = 6 ∧ IsGreatest (codeDimensions (ZMod 2) 4 diagramE5 3) 6 := by
  refine ⟨isFerrersDiagram_diagramE4, isFerrersDiagram_diagramE5, esBound_diagramE4,
    ⟨exists_code_diagramE4, ?_⟩, esBound_diagramE5, ⟨exists_code_diagramE5, ?_⟩⟩
  · rintro k ⟨C, h1, h2, rfl⟩
    have := finrank_le_esBound_of_code (ZMod 2) diagramE4 (by norm_num) C h1 h2
    rwa [esBound_diagramE4] at this
  · rintro k ⟨C, h1, h2, rfl⟩
    have := finrank_le_esBound_of_code (ZMod 2) diagramE5 (by norm_num) C h1 h2
    rwa [esBound_diagramE5] at this

/-- The `(5, 3, 𝔽₂)` instance of the puncturing–inclusion MRD conjecture
(arXiv:2604.27868v1, Conjecture 7.4) fails, by gluing and `upper_bound`. -/
theorem puncturing_inclusion_instance_false :
    ¬ ∃ (C₁ : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 4) (ZMod 2)))
        (C₂ : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))) (r : Fin 5),
      MinRankAtLeast C₁ 3 ∧ Module.finrank (ZMod 2) C₁ = 10 ∧
      MinRankAtLeast C₂ 2 ∧ Module.finrank (ZMod 2) C₂ = 12 ∧
      ∀ M ∈ C₁, M.submatrix r.succAbove id ∈ C₂ :=
  no_puncturing_pair upper_bound

/-- Corollary 11, second sentence: an irreducible pair on which the bound is not attained. -/
theorem not_attained_irreducible (d : ℕ) (hd : 3 ≤ d) :
    ∃ (m n : ℕ) (c : Fin n → ℕ), IsFerrersDiagram m c ∧ ¬ IsReducible c d ∧
      ∀ k ∈ codeDimensions (ZMod 2) m c d, k < esBound c d :=
  exists_irreducible_not_attained d hd

/-- `IsReducible` is not vacuous: the `3 × 4` rectangle is a Ferrers diagram and is reducible at
distance `3`, by a cell added below its first column (the bound rises from `4` to `5`). With
`not_attained_irreducible`, both `IsReducible` and its negation hold somewhere. -/
theorem isReducible_satisfiable :
    IsFerrersDiagram 3 ![3, 3, 3, 3] ∧ IsReducible ![3, 3, 3, 3] 3 := by
  refine ⟨⟨?_, by decide, ⟨0, rfl⟩⟩, Or.inr (Or.inl ⟨0, ?_, ?_⟩)⟩
  · intro a b h
    revert a b
    decide
  · intro a b h
    revert a b
    decide
  · have h1 : esBound ![3, 3, 3, 3] 3 = 4 :=
      le_antisymm ((ciInf_le (OrderBot.bddBelow _) 0).trans (by decide)) (le_ciInf (by decide))
    have h2 : esBound (Function.update ![3, 3, 3, 3] 0 (![3, 3, 3, 3] 0 + 1)) 3 = 5 :=
      le_antisymm ((ciInf_le (OrderBot.bddBelow _) 0).trans (by decide)) (le_ciInf (by decide))
    rw [h1, h2]

/-- The family `E_n`, `n ≥ 4`: it contains `(3, 3, 1, 1)`, `(4, 4, 4, 1, 1)` and `E`, and every
`(E_n, 3)` is irreducible (Introduction and Remark 8). -/
theorem irreducible_family :
    diagramEn 4 = diagramE4 ∧ diagramEn 5 = diagramE5 ∧ diagramEn 6 = diagramE ∧
    ∀ n, 4 ≤ n → IsFerrersDiagram (n - 1) (diagramEn n) ∧ ¬ IsReducible (diagramEn n) 3 := by
  refine ⟨diagramEn_four, diagramEn_five, diagramEn_six, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  exact ⟨isFerrersDiagram_diagramEn m, not_isReducible_diagramEn m⟩

/-- The transposed diagram `(6, 4, 4, 4, 4)` of `E`: the pair with distance `3` is irreducible
(Remark 7). -/
theorem irreducible_transpose :
    conjugateDiagram 5 diagramE = ![6, 4, 4, 4, 4] ∧
    IsFerrersDiagram 6 (conjugateDiagram 5 diagramE) ∧
    ¬ IsReducible (conjugateDiagram 5 diagramE) 3 := by
  rw [conjugateDiagram_diagramE]
  exact ⟨rfl, isFerrersDiagram_transpose, not_isReducible_transpose⟩

end CounterexampleEtzion
