module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# A counterexample to the Etzion–Silberstein conjecture

Formal statement of arXiv:2608.08478v2 (J. Prajapati): Theorem 1 and Corollary 6 (version 1
of this formalization), and, added in version 2, the Etzion–Silberstein bound the paper cites,
Proposition 9 (row-cone propagation), Corollaries 10 and 11 (the first sentence), and
Remarks 7 and 8.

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

/-- **The Etzion–Silberstein bound** [Etzion–Silberstein 2009, Theorem 1], used in
arXiv:2608.08478v2, Section 2 and in the proof of Proposition 9. Over any field, for any
column heights `c` and any `d ≥ 1`, a linear code of `m × n` matrices supported on `c` with
minimum rank distance at least `d` has dimension at most `esBound c d`. (Stated for all column
heights; the paper states it for Ferrers diagrams, a special case.) -/
theorem finrank_le_esBound (F : Type*) [Field F] {m n : ℕ} (c : Fin n → ℕ) {d : ℕ}
    (hd : 1 ≤ d) (C : Submodule F (Matrix (Fin m) (Fin n) F))
    (hsupp : ∀ M ∈ C, SupportedOn c M) (hrank : MinRankAtLeast C d) :
    Module.finrank F C ≤ esBound c d := by
  sorry

/-- **arXiv:2608.08478v2, Proposition 9 (row-cone propagation), the bound.** With
`b = ν_min(𝒟, d) > 0` and `d ≥ 1`, the row cone `𝖱(𝒟)` has `ν_min(𝖱(𝒟), d + 1) = b`.
(Stated for all column heights; the paper assumes a nonempty Ferrers diagram.) -/
theorem rowCone_esBound {n : ℕ} (c : Fin n → ℕ) (d b : ℕ) (hd : 1 ≤ d)
    (hb : b = esBound c d) (hb0 : 0 < b) :
    esBound (rowCone c b) (d + 1) = b := by
  sorry

/-- **arXiv:2608.08478v2, Proposition 9 (row-cone propagation), the optimum.** Over any field
`F`, with `b = ν_min(𝒟, d) > 0` and `d ≥ 1`: for every `a`, `κ_F(𝖱(𝒟), d + 1) = a` if and
only if `κ_F(𝒟, d) = a`, where the row cone has one row more than the `m` rows of `𝒟`.
(Stated for all column heights; the paper assumes a nonempty Ferrers diagram.) -/
theorem rowCone_isGreatest_iff (F : Type*) [Field F] (m : ℕ) {n : ℕ} (c : Fin n → ℕ)
    (d b : ℕ) (hd : 1 ≤ d) (hb : b = esBound c d) (hb0 : 0 < b) (a : ℕ) :
    IsGreatest (codeDimensions F (m + 1) (rowCone c b) (d + 1)) a ↔
      IsGreatest (codeDimensions F m c d) a := by
  sorry

/-- **arXiv:2608.08478v2, Corollary 10.** For every `t ≥ 0`, `𝓔_t` is a Ferrers diagram with
`t + 5` rows, `ν_min(𝓔_t, t + 3) = 12`, and `κ_{𝔽₂}(𝓔_t, t + 3) = 11`. -/
theorem diagramFamily_result (t : ℕ) :
    IsFerrersDiagram (t + 5) (diagramFamily t) ∧ esBound (diagramFamily t) (t + 3) = 12 ∧
      IsGreatest (codeDimensions (ZMod 2) (t + 5) (diagramFamily t) (t + 3)) 11 := by
  sorry

/-- **arXiv:2608.08478v2, Corollary 10, the transposed diagrams** (and, at `t = 0`, Remark 7:
the transposed diagram `(6, 4, 4, 4, 4)` of `E`). For every `t ≥ 0`, the transpose of `𝓔_t` is
a Ferrers diagram with `6 + 12 t` rows, its bound at distance `t + 3` is `12`, and its binary
optimum at that distance is `11`. -/
theorem conjugate_diagramFamily_result (t : ℕ) :
    IsFerrersDiagram (6 + 12 * t) (conjugateDiagram (t + 5) (diagramFamily t)) ∧
      esBound (conjugateDiagram (t + 5) (diagramFamily t)) (t + 3) = 12 ∧
      IsGreatest (codeDimensions (ZMod 2) (6 + 12 * t)
        (conjugateDiagram (t + 5) (diagramFamily t)) (t + 3)) 11 := by
  sorry

/-- **arXiv:2608.08478v2, Corollary 11, first sentence.** For every minimum rank distance
`d ≥ 3` there is a Ferrers diagram for which the Etzion–Silberstein bound is not attained over
`𝔽₂`: every binary linear code supported on it with minimum rank distance at least `d` has
dimension below the bound. (The corollary's second sentence, on irreducible pairs, is not
stated here.) -/
theorem esBound_not_attained_every_distance (d : ℕ) (hd : 3 ≤ d) :
    ∃ (m n : ℕ) (c : Fin n → ℕ), IsFerrersDiagram m c ∧
      ∀ k ∈ codeDimensions (ZMod 2) m c d, k < esBound c d := by
  sorry

/-- **arXiv:2608.08478v2, Remark 8.** The two smaller diagrams of the family attain their
bounds over `𝔽₂` at distance `3`: both are Ferrers diagrams, `ν_min(E₄, 3) = 2 = κ_{𝔽₂}(E₄, 3)` and
`ν_min(E₅, 3) = 6 = κ_{𝔽₂}(E₅, 3)`. -/
theorem smaller_diagrams_attain :
    IsFerrersDiagram 3 diagramE4 ∧ IsFerrersDiagram 4 diagramE5 ∧
    esBound diagramE4 3 = 2 ∧ IsGreatest (codeDimensions (ZMod 2) 3 diagramE4 3) 2 ∧
    esBound diagramE5 3 = 6 ∧ IsGreatest (codeDimensions (ZMod 2) 4 diagramE5 3) 6 := by
  sorry

end CounterexampleEtzion
