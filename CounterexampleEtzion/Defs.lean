module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Shared definitions matching `Challenge.lean`

Every custom definition restated in `Challenge.lean` lives in this single module, in the exact
same declaration order as in `Challenge.lean`. Proofs belong in `Basic.lean` and `Lemmas/*.lean`.

Conventions follow arXiv:2608.08478v2, Section 2: a Ferrers diagram is given by its column
heights, dots are top-aligned and heights are nonincreasing from left to right. Rows and columns
are indexed from `0`.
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

/-- The row cone `𝖱(𝒟)` of arXiv:2608.08478v2, Proposition 9: for column heights
`c = (c₁, …, cₙ)` and `b : ℕ`, the column heights `(c₁ + 1, …, cₙ + 1, 1, …, 1)` with `b`
trailing ones. It places one new row above the diagram and then appends `b` one-dot columns. -/
def rowCone {n : ℕ} (c : Fin n → ℕ) (b : ℕ) : Fin (n + b) → ℕ :=
  Fin.append (fun j => c j + 1) (fun _ : Fin b => 1)

/-- The dimensions of the linear codes over `F` of `m × n` matrices supported on the diagram
with column heights `c` and with minimum rank distance at least `d`. The paper's optimum
`κ_F(𝒟, d)` (arXiv:2608.08478v2, Section 7) is the greatest element of this set, so
`IsGreatest (codeDimensions F m c d) a` says that `κ_F(𝒟, d) = a`. -/
def codeDimensions (F : Type*) [Field F] (m : ℕ) {n : ℕ} (c : Fin n → ℕ) (d : ℕ) : Set ℕ :=
  {k | ∃ C : Submodule F (Matrix (Fin m) (Fin n) F),
    (∀ M ∈ C, SupportedOn c M) ∧ MinRankAtLeast C d ∧ Module.finrank F C = k}

/-- The diagram `𝓔_t` of arXiv:2608.08478v2, Corollary 10, with `t + 5` rows and `6 + 12 t`
columns: four columns of height `t + 5`, two of height `t + 1`, then twelve columns of each
height `t, t - 1, …, 1` (none when `t = 0`). Column `j ≥ 6` lies in the block of height
`t - (j - 6) / 12`; that subtraction never truncates, since `(j - 6) / 12 ≤ t - 1` there. -/
def diagramFamily (t : ℕ) : Fin (6 + 12 * t) → ℕ := fun j =>
  if (j : ℕ) < 4 then t + 5 else if (j : ℕ) < 6 then t + 1 else t - ((j : ℕ) - 6) / 12

/-- The transposed (conjugate) diagram: for a diagram with `m` rows and column heights `c`,
the diagram whose column `i` (for `i < m`) has height the number of dots in row `i`, that is,
the number of columns `j` with `i < c j`. For Ferrers diagrams, matrix transposition maps
matrices supported on `c` to matrices supported on it. -/
def conjugateDiagram {n : ℕ} (m : ℕ) (c : Fin n → ℕ) : Fin m → ℕ := fun i =>
  (Finset.univ.filter fun j : Fin n => (i : ℕ) < c j).card

/-- The diagram `E₄ = (3, 3, 1, 1)` of arXiv:2608.08478v2, Remark 8. -/
def diagramE4 : Fin 4 → ℕ := ![3, 3, 1, 1]

/-- The diagram `E₅ = (4, 4, 4, 1, 1)` of arXiv:2608.08478v2, Remark 8. -/
def diagramE5 : Fin 5 → ℕ := ![4, 4, 4, 1, 1]

end CounterexampleEtzion
