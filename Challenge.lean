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
Proposition 9 (row-cone propagation), Corollaries 10 and 11,
Remarks 7 and 8, the rank distributions of the explicit codes of Section 6, after
Corollary 10 and of Remark 8, the second sentence of Corollary 11 (an irreducible pair, in the
sense of Couvée and Neri, arXiv:2604.27868v1), and the failure of the `(5, 3, 𝔽₂)` instance of
their puncturing–inclusion MRD conjecture (Section 6). Last, the diagrams the paper calls
irreducible are irreducible at distance `3`: the family `E_n` for `n ≥ 4` (Introduction and
Remark 8) and the transposed diagram `(6, 4, 4, 4, 4)` (Remark 7).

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

/-- The number of matrices of rank `k` in the code `C`. The paper writes a rank distribution as
`0^(a_0) 3^(a_3) 4^(a_4) …`, meaning `rankCount C k = a_k` for the ranks listed and `0` for every
other rank. -/
noncomputable def rankCount {F : Type*} [Field F] {m n : ℕ}
    (C : Submodule F (Matrix (Fin m) (Fin n) F)) (k : ℕ) : ℕ :=
  Nat.card {M : Matrix (Fin m) (Fin n) F // M ∈ C ∧ M.rank = k}

/-- The eleven generators of the dimension-`11` code of arXiv:2608.08478v2, Section 6. The paper
displays each by its six columns as five-bit integers, with the top entry in bit zero; here each
is the corresponding `5 × 6` matrix over `𝔽₂`, rows and columns indexed from `0`. -/
def genE : Fin 11 → Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  ![!![1, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0],
    !![0, 0, 0, 1, 0, 0; 1, 0, 0, 1, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0],
    !![0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0; 1, 0, 1, 1, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 1, 0, 0],
    !![0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0; 1, 0, 1, 1, 0, 0; 0, 0, 0, 1, 0, 0],
    !![0, 0, 0, 1, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 1, 1, 0, 0; 0, 0, 0, 0, 0, 0; 1, 0, 1, 1, 0, 0],
    !![0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 1, 1, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 1, 0, 0],
    !![0, 0, 0, 1, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 1, 1, 0, 0; 0, 0, 1, 1, 0, 0; 0, 0, 0, 1, 0, 0],
    !![0, 0, 0, 1, 0, 0; 0, 0, 0, 1, 0, 0; 0, 1, 0, 1, 0, 0; 0, 0, 1, 1, 0, 0; 0, 0, 1, 1, 0, 0],
    !![0, 0, 1, 1, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0; 0, 1, 0, 1, 0, 0; 0, 0, 1, 1, 0, 0],
    !![0, 0, 1, 1, 0, 0; 0, 0, 1, 1, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 1, 0, 1, 0, 0],
    !![0, 0, 1, 0, 0, 1; 0, 0, 1, 1, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0]]

/-- The dimension-`11` code of arXiv:2608.08478v2, Section 6: the span of `genE`. -/
noncomputable def codeE : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 6) (ZMod 2)) :=
  Submodule.span (ZMod 2) (Set.range genE)

/-- The recursively constructed basis of arXiv:2608.08478v2, after Corollary 10, for the
diagrams `𝓔_t`: `M_i^(0)` is `genE i`, and `M_i^(t+1)` is the block matrix
`[[0, e_i], [M_i^(t), 0]]`. Its new top row (row `0`) is zero in the `6 + 12 t` old columns and
is the standard vector `e_i` of `𝔽₂^12` in the twelve new columns, which come after the old
ones, as in `rowCone`; the rows below hold `M_i^(t)` in the old columns and zeros in the new
ones. With `i < 11`, `e_i` is one of the first eleven standard vectors, as in the paper. -/
def genFamily : (t : ℕ) → Fin 11 → Matrix (Fin (t + 5)) (Fin (6 + 12 * t)) (ZMod 2)
  | 0, i => genE i
  | t + 1, i => Matrix.of fun r c =>
      Fin.cases (if (c : ℕ) = 6 + 12 * t + i then 1 else 0)
        (fun r' => if h : (c : ℕ) < 6 + 12 * t then genFamily t i r' ⟨c, h⟩ else 0) r

/-- The code of arXiv:2608.08478v2, after Corollary 10, at stage `t`: the span of
`genFamily t`. At `t = 0` it is `codeE`. -/
noncomputable def codeFamily (t : ℕ) :
    Submodule (ZMod 2) (Matrix (Fin (t + 5)) (Fin (6 + 12 * t)) (ZMod 2)) :=
  Submodule.span (ZMod 2) (Set.range (genFamily t))

/-- The six generators of the `[E₅, 6, 3]₂` code of arXiv:2608.08478v2, Remark 8, which the
paper includes with its verification package (`anc/e5_dim6_certificate.json` in the arXiv
source, field `basis_column_masks`, where bit `r` of a column mask is row `r` and bit `0` is
the top row); here each is the corresponding `4 × 5` matrix over `𝔽₂`. -/
def genE5 : Fin 6 → Matrix (Fin 4) (Fin 5) (ZMod 2) :=
  ![!![1, 0, 0, 0, 0; 1, 1, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 1, 0, 0],
    !![0, 0, 0, 1, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 0; 0, 1, 0, 0, 0],
    !![0, 0, 0, 1, 1; 0, 1, 0, 0, 0; 0, 0, 0, 0, 0; 1, 0, 0, 0, 0],
    !![1, 0, 0, 1, 0; 0, 1, 1, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 0],
    !![1, 1, 0, 0, 1; 1, 1, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, 0],
    !![1, 1, 1, 0, 0; 0, 0, 1, 0, 0; 1, 0, 0, 0, 0; 0, 0, 0, 0, 0]]

/-- The `[E₅, 6, 3]₂` code of arXiv:2608.08478v2, Remark 8: the span of `genE5`. -/
noncomputable def codeE5 : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 5) (ZMod 2)) :=
  Submodule.span (ZMod 2) (Set.range genE5)

/-- The pair `(𝒟, d)` is reducible in the sense of Couvée and Neri (arXiv:2604.27868v1,
Definitions 3.2 and 3.4), for a diagram `𝒟` given by column heights `c` with no empty column, as
`IsFerrersDiagram` requires: some Ferrers diagram `𝒟'` that differs from `𝒟` in one cell has
`𝒟' →_d 𝒟`. By Definition 3.2, for `𝒟'` smaller by a removable cell this means
`ν_min(𝒟', d) = ν_min(𝒟, d)`, and for `𝒟'` larger by an addable cell it means that the bounds
differ, which by Proposition 3.1 there is `ν_min(𝒟', d) = ν_min(𝒟, d) + 1`. The three cases: the
bottom cell of column `j` is removed; a cell is added below column `j`; a column of height `1` is
added on the right. `Antitone` says that the neighbour `𝒟'` is again a Ferrers diagram. The
neighbour may have one more row than `𝒟` (a cell added below column `0`) or one more column: the
source allows `𝒟'` of any order. A cell removed from a last column of height `1` leaves a zero
height, which no cut counts. The cuts in `esBound` are the source's as its remark and example
give them (the cells left after deleting the first `j` columns and the first `d - 1 - j` rows),
not as its displayed formula does, whose terms are `c_i - d + j` where `esCut` has
`c_i - d + j + 1`. -/
def IsReducible {n : ℕ} (c : Fin n → ℕ) (d : ℕ) : Prop :=
  (∃ j : Fin n, 0 < c j ∧ Antitone (Function.update c j (c j - 1)) ∧
      esBound (Function.update c j (c j - 1)) d = esBound c d) ∨
  (∃ j : Fin n, Antitone (Function.update c j (c j + 1)) ∧
      esBound (Function.update c j (c j + 1)) d = esBound c d + 1) ∨
  (Antitone (Fin.snoc c 1 : Fin (n + 1) → ℕ) ∧
      esBound (Fin.snoc c 1 : Fin (n + 1) → ℕ) d = esBound c d + 1)

/-- The family `E_n = (n - 1, …, n - 1, 1, 1)` of arXiv:2608.08478v2, Remark 8, and of Couvée and
Neri (arXiv:2604.27868v1, Section 6): `n` columns, the first `n - 2` of height `n - 1` and the
last two of height `1`. Column `j` (counted from `0`) has height `n - 1` when `j + 2 < n` and
height `1` otherwise. Couvée and Neri's classification lists this family for `n ≥ 4`. -/
def diagramEn (n : ℕ) : Fin n → ℕ := fun j => if (j : ℕ) + 2 < n then n - 1 else 1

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
dimension below the bound. (The corollary's second sentence, on irreducible pairs, is
`esBound_not_attained_irreducible` below.) -/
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

/-- **arXiv:2608.08478v2, Section 6, the rank distribution `0^1 3^605 4^1098 5^344`.** The code
`codeE` is supported on `E`, has dimension `11`, and has `1`, `605`, `1098` and `344` members of
rank `0`, `3`, `4` and `5`. These add up to `2^11`, so no other rank occurs. -/
theorem codeE_rank_distribution :
    (∀ M ∈ codeE, SupportedOn diagramE M) ∧ Module.finrank (ZMod 2) codeE = 11 ∧
      rankCount codeE 0 = 1 ∧ rankCount codeE 3 = 605 ∧ rankCount codeE 4 = 1098 ∧
      rankCount codeE 5 = 344 := by
  sorry

/-- **arXiv:2608.08478v2, after Corollary 10, the rank distribution
`0^1 (3+t)^605 (4+t)^1098 (5+t)^344`.** For every `t ≥ 0`, the code `codeFamily t` is supported
on `𝓔_t`, has dimension `11`, and has `1`, `605`, `1098` and `344` members of rank `0`, `t + 3`,
`t + 4` and `t + 5`. These add up to `2^11`, so no other rank occurs. -/
theorem codeFamily_rank_distribution (t : ℕ) :
    (∀ M ∈ codeFamily t, SupportedOn (diagramFamily t) M) ∧
      Module.finrank (ZMod 2) (codeFamily t) = 11 ∧
      rankCount (codeFamily t) 0 = 1 ∧ rankCount (codeFamily t) (t + 3) = 605 ∧
      rankCount (codeFamily t) (t + 4) = 1098 ∧ rankCount (codeFamily t) (t + 5) = 344 := by
  sorry

/-- **arXiv:2608.08478v2, Remark 8, the rank distribution `0^1 3^57 4^6`.** The code `codeE5`
is supported on `E₅`, has dimension `6`, and has `1`, `57` and `6` members of rank `0`, `3` and
`4`. These add up to `2^6`, so no other rank occurs. -/
theorem codeE5_rank_distribution :
    (∀ M ∈ codeE5, SupportedOn diagramE5 M) ∧ Module.finrank (ZMod 2) codeE5 = 6 ∧
      rankCount codeE5 0 = 1 ∧ rankCount codeE5 3 = 57 ∧ rankCount codeE5 4 = 6 := by
  sorry

/-- **arXiv:2608.08478v2, Section 6, after the Corollary: the `(n, d, 𝔽) = (5, 3, 𝔽₂)` instance of
the puncturing–inclusion MRD conjecture fails.** Conjecture 7.4 of Couvée and Neri
(arXiv:2604.27868v1) says: for `1 < d < n` and a finite field `𝔽` there is an
`[n × (n-1), n(n-d), d]` MRD code whose puncturing on one row is contained in an
`[(n-1) × (n-1), (n-1)(n-d+1), d-1]` MRD code. For `n = 5` and `d = 3` that is a code of `5 × 4`
matrices of dimension `5 · 2 = 10` and minimum rank distance `3`, and a code of `4 × 4` matrices
of dimension `4 · 3 = 12` and minimum rank distance `2`. No such pair exists over `𝔽₂`, whichever
row `r` is punctured: `M.submatrix r.succAbove id` is `M` with row `r` deleted. The minimum rank
distances are asked to be at least `3` and `2`, not exactly; that admits more pairs, so it makes
the negation stronger. -/
theorem puncturingInclusion_instance_false :
    ¬ ∃ (C₁ : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 4) (ZMod 2)))
        (C₂ : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))) (r : Fin 5),
      MinRankAtLeast C₁ 3 ∧ Module.finrank (ZMod 2) C₁ = 10 ∧
      MinRankAtLeast C₂ 2 ∧ Module.finrank (ZMod 2) C₂ = 12 ∧
      ∀ M ∈ C₁, M.submatrix r.succAbove id ∈ C₂ := by
  sorry

/-- **arXiv:2608.08478v2, Corollary 11, second sentence.** For every minimum rank distance
`d ≥ 3` there is an irreducible Ferrers-diagram pair for which the Etzion–Silberstein bound is
not attained over `𝔽₂`: a Ferrers diagram `c` such that `(c, d)` is not reducible and every binary
linear code supported on `c` with minimum rank distance at least `d` has dimension below the
bound. The diagram is not named: this states existence, as the corollary does. The proof does not
follow the paper's citation of Couvée and Neri's Corollary 3.13; see `formalization.yaml`. -/
theorem esBound_not_attained_irreducible (d : ℕ) (hd : 3 ≤ d) :
    ∃ (m n : ℕ) (c : Fin n → ℕ), IsFerrersDiagram m c ∧ ¬ IsReducible c d ∧
      ∀ k ∈ codeDimensions (ZMod 2) m c d, k < esBound c d := by
  sorry

/-- **arXiv:2608.08478v2, Introduction ("the irreducible diagram `E_6`") and Remark 8 ("the
irreducible family `E_n`").** The family `diagramEn` contains the paper's three diagrams
`E_4 = (3, 3, 1, 1)`, `E_5 = (4, 4, 4, 1, 1)` and `E_6 = E = (5, 5, 5, 5, 1, 1)`, and for every
`n ≥ 4` the diagram `E_n` is a Ferrers diagram with `n - 1` rows such that the pair `(E_n, 3)` is
not reducible. This is the part of Couvée and Neri's classification at `d = 3`
(arXiv:2604.27868v1, Theorem 6.1) that says the pairs `(E_n, 3)`, `n ≥ 4`, are irreducible. The
classification is not formalized: the proof here is direct from `IsReducible`. -/
theorem diagramEn_irreducible :
    diagramEn 4 = diagramE4 ∧ diagramEn 5 = diagramE5 ∧ diagramEn 6 = diagramE ∧
    ∀ n, 4 ≤ n → IsFerrersDiagram (n - 1) (diagramEn n) ∧ ¬ IsReducible (diagramEn n) 3 := by
  sorry

/-- **arXiv:2608.08478v2, Remark 7 ("the irreducible pair `(F_6, 3)`").** The transposed diagram
`F_6 = Eᵀ` has column heights `(6, 4, 4, 4, 4)`, it is a Ferrers diagram with `6` rows, and the
pair `(F_6, 3)` is not reducible. In Couvée and Neri's classification at `d = 3`
(arXiv:2604.27868v1, Theorem 6.1) this is the member `n = 6` of the family `F_n` of transposes of
the `E_n`, written there with a last column of height `0`. The classification is not formalized:
the proof here is direct from `IsReducible`. Of the family `F_n`, only `n = 6` is stated. -/
theorem conjugate_diagramE_irreducible :
    conjugateDiagram 5 diagramE = ![6, 4, 4, 4, 4] ∧
    IsFerrersDiagram 6 (conjugateDiagram 5 diagramE) ∧
    ¬ IsReducible (conjugateDiagram 5 diagramE) 3 := by
  sorry

end CounterexampleEtzion
