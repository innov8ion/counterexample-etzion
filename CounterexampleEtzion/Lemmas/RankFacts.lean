module

public import Mathlib
public import CounterexampleEtzion.Defs

@[expose] public section

/-!
# Rank facts for the Etzion–Silberstein bound and the row cone

Rank is subadditive; a matrix supported on `k` rows (or `k` columns) has rank at most `k`;
deleting the top row lowers rank by at most one; and the row-cone lift
`liftMatrix M v`, with `M` below the new top row and `v ≠ 0` in the new columns of that row,
has rank at least `rank M + 1` (arXiv:2608.08478v2, proof of Proposition 9).
-/

namespace CounterexampleEtzion

/-- Rank is subadditive. -/
theorem rank_add_le_add {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n F) : (A + B).rank ≤ A.rank + B.rank := by
  sorry

/-- A matrix whose nonzero entries all lie in the rows of `s` has rank at most `#s`. -/
theorem rank_le_card_of_rows {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n F) (s : Finset m) (h : ∀ i, i ∉ s → ∀ j, A i j = 0) :
    A.rank ≤ s.card := by
  sorry

/-- A matrix whose nonzero entries all lie in the columns of `s` has rank at most `#s`. -/
theorem rank_le_card_of_cols {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n F) (s : Finset n) (h : ∀ j, j ∉ s → ∀ i, A i j = 0) :
    A.rank ≤ s.card := by
  sorry

/-- Delete the top row and the last `b` columns. -/
def dropTop {F : Type*} {m n b : ℕ} (N : Matrix (Fin (m + 1)) (Fin (n + b)) F) :
    Matrix (Fin m) (Fin n) F :=
  Matrix.of fun i j => N i.succ (Fin.castAdd b j)

/-- If the last `b` columns vanish below the top row, deleting the top row and those columns
lowers rank by at most one. -/
theorem rank_le_rank_dropTop_add_one {F : Type*} [Field F] {m n b : ℕ}
    (N : Matrix (Fin (m + 1)) (Fin (n + b)) F)
    (hN : ∀ (i : Fin m) (j : Fin b), N i.succ (Fin.natAdd n j) = 0) :
    N.rank ≤ (dropTop N).rank + 1 := by
  sorry

/-- The row-cone lift: the new top row is `(0, v)` and the rows below are `(M i, 0)`. -/
def liftMatrix {F : Type*} [Zero F] {m n b : ℕ} (M : Matrix (Fin m) (Fin n) F)
    (v : Fin b → F) : Matrix (Fin (m + 1)) (Fin (n + b)) F :=
  Matrix.of fun i j =>
    Fin.cases (motive := fun _ => F) (Fin.append (fun _ : Fin n => (0 : F)) v j)
      (fun i' => Fin.append (M i') (fun _ : Fin b => (0 : F)) j) i

theorem dropTop_liftMatrix {F : Type*} [Zero F] {m n b : ℕ} (M : Matrix (Fin m) (Fin n) F)
    (v : Fin b → F) : dropTop (liftMatrix M v) = M := by
  sorry

/-- The block-rank lemma: with `v ≠ 0`, the lift has rank at least `rank M + 1`. -/
theorem rank_liftMatrix_ge {F : Type*} [Field F] {m n b : ℕ} (M : Matrix (Fin m) (Fin n) F)
    (v : Fin b → F) (hv : v ≠ 0) : M.rank + 1 ≤ (liftMatrix M v).rank := by
  sorry

end CounterexampleEtzion
