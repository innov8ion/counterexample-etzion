module

public import CounterexampleEtzion.Lemmas.ESBound

@[expose] public section

/-!
# One-cell changes of a diagram, and sources

A cell added to a diagram raises the bound by `0` or `1`, and a bound-attaining code is carried
along the edge between the two diagrams (arXiv:2604.27868v1, Proposition 3.1, over any field).

For `d ≥ 2` the defect `|𝒟| - ν_min(𝒟, d)` bounds the number of nonempty columns and every
height. Going backwards along an edge, either the defect drops, or it stays and the size rises.
So every backward chain ends, at a diagram with no incoming edge. This argument is the
formalization's own; it takes the place of Propositions 3.10 and 3.12 and Corollary 3.13 of
arXiv:2604.27868v1, which are not formalized.
-/

namespace CounterexampleEtzion

open Module

/-- The number of cells. -/
def dsize {n : ℕ} (c : Fin n → ℕ) : ℕ := ∑ i, c i

/-- The defect `|𝒟| − ν_min(𝒟, d)`. -/
noncomputable def defect {n : ℕ} (c : Fin n → ℕ) (d : ℕ) : ℕ := dsize c - esBound c d

/-- For `d ≥ 2`, the number of nonempty columns is at most the defect. -/
theorem card_pos_le_defect {n : ℕ} (c : Fin n → ℕ) {d : ℕ} (hd : 2 ≤ d) :
    (Finset.univ.filter fun i : Fin n => 0 < c i).card ≤ defect c d := by
  sorry

/-- `Inc d c' c`: the diagrams `c'` and `c` differ in one cell and the edge points from `c'`
to `c` (arXiv:2604.27868v1, Definition 3.2). Both are written with the same number of columns. -/
def Inc {N : ℕ} (d : ℕ) (c' c : Fin N → ℕ) : Prop :=
  ∃ j, (0 < c j ∧ c' = Function.update c j (c j - 1) ∧ esBound c' d = esBound c d) ∨
    (c' = Function.update c j (c j + 1) ∧ esBound c' d = esBound c d + 1)

/-- Every diagram has an ancestor (possibly itself) with no incoming edge, of no larger defect,
from which bound-attaining codes are carried forward to it. -/
theorem exists_source (F : Type*) [Field F] {N d : ℕ} (m : ℕ) (hd : 2 ≤ d) :
    ∀ c : Fin N → ℕ, Antitone c → ∃ s : Fin N → ℕ, Antitone s ∧ defect s d ≤ defect c d ∧
      (∀ s', Antitone s' → ¬ Inc d s' s) ∧
      (esBound s d ∈ codeDimensions F m s d → esBound c d ∈ codeDimensions F m c d) := by
  sorry

end CounterexampleEtzion
