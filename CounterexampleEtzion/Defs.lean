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

end CounterexampleEtzion
