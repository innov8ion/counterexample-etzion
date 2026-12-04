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
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  refine le_trans (Submodule.finrank_mono (LinearMap.range_add_le _ _)) ?_
  exact Submodule.finrank_add_le_finrank_add_finrank _ _

/-- A matrix whose nonzero entries all lie in the rows of `s` has rank at most `#s`. -/
theorem rank_le_card_of_rows {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n F) (s : Finset m) (h : ∀ i, i ∉ s → ∀ j, A i j = 0) :
    A.rank ≤ s.card := by
  classical
  rw [Matrix.rank_eq_finrank_span_row]
  have hle : Submodule.span F (Set.range A.row) ≤ Submodule.span F ↑(s.image A.row) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ s
    · exact Submodule.subset_span (by simp only [Finset.coe_image]; exact ⟨i, hi, rfl⟩)
    · have : A.row i = 0 := funext fun j => h i hi j
      rw [this]; exact Submodule.zero_mem _
  refine (Submodule.finrank_mono hle).trans ?_
  exact (finrank_span_finset_le_card _).trans Finset.card_image_le

/-- A matrix whose nonzero entries all lie in the columns of `s` has rank at most `#s`. -/
theorem rank_le_card_of_cols {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n F) (s : Finset n) (h : ∀ j, j ∉ s → ∀ i, A i j = 0) :
    A.rank ≤ s.card := by
  rw [← Matrix.rank_transpose]
  exact rank_le_card_of_rows A.transpose s fun j hj i => h j hj i

/-- Delete the top row and the last `b` columns. -/
def dropTop {F : Type*} {m n b : ℕ} (N : Matrix (Fin (m + 1)) (Fin (n + b)) F) :
    Matrix (Fin m) (Fin n) F :=
  Matrix.of fun i j => N i.succ (Fin.castAdd b j)

/-- Padding a vector by `b` zeros on the right, as a linear map. -/
def appendZeroLin (F : Type*) [Field F] (n b : ℕ) : (Fin n → F) →ₗ[F] (Fin (n + b) → F) where
  toFun x := Fin.append x (0 : Fin b → F)
  map_add' x y := by
    ext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp
  map_smul' c x := by
    ext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp

theorem appendZeroLin_apply {F : Type*} [Field F] {n b : ℕ} (x : Fin n → F) :
    appendZeroLin F n b x = Fin.append x (0 : Fin b → F) := rfl

theorem appendZeroLin_injective {F : Type*} [Field F] {n b : ℕ} :
    Function.Injective (appendZeroLin F n b) := by
  intro x y hxy
  funext k
  have := congr_fun hxy (Fin.castAdd b k)
  simpa [appendZeroLin_apply] using this

/-- If the last `b` columns vanish below the top row, deleting the top row and those columns
lowers rank by at most one. -/
theorem rank_le_rank_dropTop_add_one {F : Type*} [Field F] {m n b : ℕ}
    (N : Matrix (Fin (m + 1)) (Fin (n + b)) F)
    (hN : ∀ (i : Fin m) (j : Fin b), N i.succ (Fin.natAdd n j) = 0) :
    N.rank ≤ (dropTop N).rank + 1 := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  set W := Submodule.span F (Set.range (dropTop N).row)
  have hle : Submodule.span F (Set.range N.row) ≤
      Submodule.span F {N 0} ⊔ W.map (appendZeroLin F n b) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun k => ?_) i
    · exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · refine Submodule.mem_sup_right ⟨(dropTop N).row k, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
      funext j
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · simp [appendZeroLin_apply, dropTop, Matrix.row]
      · simp [appendZeroLin_apply, Matrix.row, hN]
  refine (Submodule.finrank_mono hle).trans ?_
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
  rw [add_comm]
  refine add_le_add (Submodule.finrank_map_le _ _) ?_
  exact (finrank_span_le_card ({N 0} : Set _)).trans (by simp)

/-- The row-cone lift: the new top row is `(0, v)` and the rows below are `(M i, 0)`. -/
def liftMatrix {F : Type*} [Zero F] {m n b : ℕ} (M : Matrix (Fin m) (Fin n) F)
    (v : Fin b → F) : Matrix (Fin (m + 1)) (Fin (n + b)) F :=
  Matrix.of fun i j =>
    Fin.cases (motive := fun _ => F) (Fin.append (fun _ : Fin n => (0 : F)) v j)
      (fun i' => Fin.append (M i') (fun _ : Fin b => (0 : F)) j) i

theorem dropTop_liftMatrix {F : Type*} [Zero F] {m n b : ℕ} (M : Matrix (Fin m) (Fin n) F)
    (v : Fin b → F) : dropTop (liftMatrix M v) = M := by
  ext i j
  simp [dropTop, liftMatrix]

/-- The block-rank lemma: with `v ≠ 0`, the lift has rank at least `rank M + 1`. -/
theorem rank_liftMatrix_ge {F : Type*} [Field F] {m n b : ℕ} (M : Matrix (Fin m) (Fin n) F)
    (v : Fin b → F) (hv : v ≠ 0) : M.rank + 1 ≤ (liftMatrix M v).rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  set L := liftMatrix M v
  set S := Submodule.span F (Set.range M.row)
  have hfin : Module.finrank F (S.map (appendZeroLin F n b)) = Module.finrank F S :=
    (Submodule.equivMapOfInjective _ appendZeroLin_injective S).finrank_eq.symm
  rw [← hfin, Nat.add_one_le_iff]
  apply Submodule.finrank_lt_finrank_of_lt
  rw [lt_iff_le_and_ne]
  constructor
  · rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨k.succ, ?_⟩
    funext j
    simp [L, liftMatrix, appendZeroLin_apply, Matrix.row]
    rfl
  · intro heq
    obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hv
    have hmem : L 0 ∈ S.map (appendZeroLin F n b) := by
      rw [heq]; exact Submodule.subset_span ⟨0, rfl⟩
    obtain ⟨x, -, hx⟩ := hmem
    have := congr_fun hx (Fin.natAdd n j0)
    simp [L, liftMatrix, appendZeroLin_apply] at this
    exact hj0 this.symm

end CounterexampleEtzion
