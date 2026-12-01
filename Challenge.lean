module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# A counterexample to the Etzion–Silberstein conjecture

Formal statement of arXiv:2608.08478v2 (J. Prajapati), Theorem 1 and the Corollary in Section 6.

Conventions (paper, Section 2): a Ferrers diagram is given by its column heights `c`; dots are
top-aligned and heights are nonincreasing from left to right, so position `(i, j)` (rows and
columns indexed from `0`) carries a dot iff `i < c j`. A linear code supported on the diagram
is a subspace of matrices vanishing off the dots; it has minimum rank distance at least `d` when
every nonzero member has rank at least `d`. Rank is Mathlib's `Matrix.rank` and dimension is
`Module.finrank`.

The definitions below are restated verbatim in `CounterexampleEtzion/Defs.lean`.
-/

namespace CounterexampleEtzion

/-- `c` lists the column heights of an `m`-row Ferrers diagram in the convention of
arXiv:2608.08478 (Section 2): dots are top-aligned, column heights are nonincreasing from
left to right, every column is nonempty, and some (equivalently the first) column has the
full height `m`. The dot in row `i`, column `j` (both `0`-indexed) is present iff `i < c j`. -/
def IsFerrersDiagram {n : ℕ} (m : ℕ) (c : Fin n → ℕ) : Prop :=
  Antitone c ∧ (∀ j, 0 < c j ∧ c j ≤ m) ∧ ∃ j, c j = m

/-- The matrix `M` is supported on the top-aligned Ferrers diagram with column heights `c`:
its entry in row `i`, column `j` is zero whenever that position carries no dot (`c j ≤ i`). -/
def SupportedOn {F : Type*} [Zero F] {m n : ℕ} (c : Fin n → ℕ)
    (M : Matrix (Fin m) (Fin n) F) : Prop :=
  ∀ (i : Fin m) (j : Fin n), c j ≤ (i : ℕ) → M i j = 0

/-- The linear code `C` has minimum rank distance at least `d`: every nonzero matrix in `C`
has rank at least `d`. -/
def MinRankAtLeast {F : Type*} [Field F] {m n : ℕ}
    (C : Submodule F (Matrix (Fin m) (Fin n) F)) (d : ℕ) : Prop :=
  ∀ M ∈ C, M ≠ 0 → d ≤ M.rank

/-- The cut `ν_j(𝒟, d) = ∑_{i=j+1}^{n} max{0, c_i - d + j + 1}` of arXiv:2608.08478, Section 2
(columns indexed from `1` there and from `0` here): the number of dots left after deleting the
first `j` columns and the first `d - 1 - j` rows. `Int.toNat` is `max 0 ·`. -/
def esCut {n : ℕ} (c : Fin n → ℕ) (d j : ℕ) : ℕ :=
  ∑ i : Fin n, if j ≤ (i : ℕ) then ((c i : ℤ) - d + j + 1).toNat else 0

/-- The Etzion–Silberstein bound `ν_min(𝒟, d) = min_{0 ≤ j ≤ d-1} ν_j(𝒟, d)`
[Etzion–Silberstein 2009, Theorem 1]. -/
noncomputable def esBound {n : ℕ} (c : Fin n → ℕ) (d : ℕ) : ℕ :=
  ⨅ j : Fin d, esCut c d j

/-- The Etzion–Silberstein conjecture [Etzion–Silberstein 2009]: for every finite field `F`,
every Ferrers diagram and every minimum rank distance `d ≥ 1`, some linear code supported on
the diagram with minimum rank distance at least `d` has dimension equal to the bound. -/
def EtzionSilbersteinConjecture : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (m n : ℕ) (c : Fin n → ℕ), IsFerrersDiagram m c →
    ∀ d : ℕ, 1 ≤ d → ∃ C : Submodule F (Matrix (Fin m) (Fin n) F),
      (∀ M ∈ C, SupportedOn c M) ∧ MinRankAtLeast C d ∧ Module.finrank F C = esBound c d

/-- The `5 × 6` Ferrers diagram `E = E₆` with column heights `(5, 5, 5, 5, 1, 1)`. -/
def diagramE : Fin 6 → ℕ := ![5, 5, 5, 5, 1, 1]

/-- **arXiv:2608.08478v2, Theorem 1 and its Corollary.** For the Ferrers diagram
`E = (5, 5, 5, 5, 1, 1)` and minimum rank distance `3` over `𝔽₂`: `E` is a Ferrers diagram,
its Etzion–Silberstein bound is `12`, some binary linear code supported on `E` with minimum
rank distance at least `3` has dimension `11`, and every such code has dimension at most `11`.
So the largest such dimension is `11`, below the bound. -/
theorem main_result :
    IsFerrersDiagram 5 diagramE ∧ esBound diagramE 3 = 12 ∧
    (∃ C : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 6) (ZMod 2)),
      (∀ M ∈ C, SupportedOn diagramE M) ∧ MinRankAtLeast C 3 ∧
        Module.finrank (ZMod 2) C = 11) ∧
    (∀ C : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 6) (ZMod 2)),
      (∀ M ∈ C, SupportedOn diagramE M) → MinRankAtLeast C 3 →
        Module.finrank (ZMod 2) C ≤ 11) := by
  sorry

/-- **arXiv:2608.08478v2, Corollary (Section 6).** The Etzion–Silberstein conjecture is false. -/
theorem etzionSilberstein_false : ¬ EtzionSilbersteinConjecture := by
  sorry

end CounterexampleEtzion
