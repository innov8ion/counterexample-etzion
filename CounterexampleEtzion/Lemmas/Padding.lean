module

public import CounterexampleEtzion.Lemmas.RankFacts

@[expose] public section

/-!
# Two presentations of one diagram

Column heights that agree after extension by zeros (extra empty columns on the right, and any
number of rows that fits) have the same bound and carry codes of the same dimensions.
-/

namespace CounterexampleEtzion

/-- Column heights extended by zero beyond the last column. -/
def colHeight {n : ℕ} (c : Fin n → ℕ) (j : ℕ) : ℕ := if h : j < n then c ⟨j, h⟩ else 0

/-- For `j < d`, a cut is a sum over any range `N ≥ n` of the zero-extended heights. -/
theorem esCut_eq_sum_range {n : ℕ} (c : Fin n → ℕ) {d j : ℕ} (hj : j < d) {N : ℕ}
    (hN : n ≤ N) :
    esCut c d j = ∑ i ∈ Finset.range N,
      if j ≤ i then ((colHeight c i : ℤ) - d + j + 1).toNat else 0 := by
  unfold esCut
  have h1 : ∀ i : Fin n, (if j ≤ (i : ℕ) then ((c i : ℤ) - d + j + 1).toNat else 0) =
      (fun k : ℕ => if j ≤ k then ((colHeight c k : ℤ) - d + j + 1).toNat else 0) i := by
    intro i
    simp [colHeight, i.2]
  rw [Finset.sum_congr rfl (fun i _ => h1 i),
    Fin.sum_univ_eq_sum_range
      (fun k : ℕ => if j ≤ k then ((colHeight c k : ℤ) - d + j + 1).toNat else 0) n]
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  · intro x _ hx
    have hx' : ¬ x < n := by simpa using hx
    have h0 : colHeight c x = 0 := by simp [colHeight, hx']
    rw [h0]
    split_ifs
    · exact Int.toNat_of_nonpos (by push_cast; omega)
    · rfl

/-- Two column-height lists that agree after extension by zeros have the same bound. -/
theorem esBound_eq_of_colHeight_eq {n₁ n₂ : ℕ} (c₁ : Fin n₁ → ℕ) (c₂ : Fin n₂ → ℕ)
    (h : ∀ j, colHeight c₁ j = colHeight c₂ j) (d : ℕ) : esBound c₁ d = esBound c₂ d := by
  unfold esBound
  refine iInf_congr fun j => ?_
  rw [esCut_eq_sum_range c₁ j.2 (le_max_left n₁ n₂),
    esCut_eq_sum_range c₂ j.2 (le_max_right n₁ n₂)]
  simp only [h]

/-- The rectangular "identity" matrix: `1` on the diagonal, `0` elsewhere. -/
def padMat (F : Type*) [Field F] (a b : ℕ) : Matrix (Fin a) (Fin b) F :=
  Matrix.of fun i j => if (i : ℕ) = (j : ℕ) then 1 else 0

theorem padMat_mul_apply {F : Type*} [Field F] {a b n : ℕ} (A : Matrix (Fin b) (Fin n) F)
    (i : Fin a) (j : Fin n) :
    (padMat F a b * A) i j = if h : (i : ℕ) < b then A ⟨i, h⟩ j else 0 := by
  simp only [Matrix.mul_apply, padMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨i, h⟩ : Fin b)]
    · simp
    · intro x _ hx
      rw [ite_eq_right]
      intro hix
      exact hx (Fin.ext hix.symm)
    · simp
  · apply Finset.sum_eq_zero
    intro x _
    rw [ite_eq_right]
    have := x.2
    omega

theorem mul_padMat_apply {F : Type*} [Field F] {m a b : ℕ} (A : Matrix (Fin m) (Fin a) F)
    (i : Fin m) (j : Fin b) :
    (A * padMat F a b) i j = if h : (j : ℕ) < a then A i ⟨j, h⟩ else 0 := by
  simp only [Matrix.mul_apply, padMat, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j, h⟩ : Fin a)]
    · simp
    · intro x _ hx
      rw [ite_eq_right]
      intro hix
      exact hx (Fin.ext hix)
    · simp
  · apply Finset.sum_eq_zero
    intro x _
    rw [ite_eq_right]
    have := x.2
    omega

/-- Restrict to the common top-left block and extend by zero, as a linear map. -/
def zeroExt (F : Type*) [Field F] (m₁ n₁ m₂ n₂ : ℕ) :
    Matrix (Fin m₁) (Fin n₁) F →ₗ[F] Matrix (Fin m₂) (Fin n₂) F where
  toFun A := padMat F m₂ m₁ * A * padMat F n₁ n₂
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r A := by simp

theorem zeroExt_apply {F : Type*} [Field F] {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) F)
    (i : Fin m₂) (j : Fin n₂) :
    zeroExt F m₁ n₁ m₂ n₂ A i j =
      if h : (i : ℕ) < m₁ ∧ (j : ℕ) < n₁ then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 := by
  show (padMat F m₂ m₁ * A * padMat F n₁ n₂) i j = _
  rw [mul_padMat_apply]
  by_cases hj : (j : ℕ) < n₁
  · rw [dite_eq_left hj, padMat_mul_apply]
    by_cases hi : (i : ℕ) < m₁ <;> simp [hi, hj]
  · simp [hj]

theorem rank_zeroExt_le {F : Type*} [Field F] {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) F) : (zeroExt F m₁ n₁ m₂ n₂ A).rank ≤ A.rank := by
  show (padMat F m₂ m₁ * A * padMat F n₁ n₂).rank ≤ A.rank
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Two presentations of the same diagram (possibly with extra zero columns and extra rows)
carry codes of the same dimensions. Only the target needs enough rows. -/
theorem codeDimensions_subset_of_colHeight_eq (F : Type*) [Field F] {m₁ n₁ m₂ n₂ : ℕ}
    (c₁ : Fin n₁ → ℕ) (c₂ : Fin n₂ → ℕ) (h : ∀ j, colHeight c₁ j = colHeight c₂ j)
    (h₂ : ∀ j, c₂ j ≤ m₂) (d : ℕ) :
    codeDimensions F m₁ c₁ d ⊆ codeDimensions F m₂ c₂ d := by
  rintro k ⟨C, hsupp, hrank, rfl⟩
  have hΨΦ : ∀ A ∈ C, zeroExt F m₂ n₂ m₁ n₁ (zeroExt F m₁ n₁ m₂ n₂ A) = A := by
    intro A hA
    ext i j
    rw [zeroExt_apply]
    split_ifs with hij
    · rw [zeroExt_apply, dite_eq_left ⟨i.2, j.2⟩]
    · symm
      apply hsupp A hA
      have hj := h j
      simp only [colHeight, j.2, dite_true, Fin.eta] at hj
      by_cases hj2 : (j : ℕ) < n₂
      · rw [dite_eq_left hj2] at hj
        have := h₂ ⟨j, hj2⟩
        omega
      · rw [dite_eq_right hj2] at hj
        omega
  refine ⟨C.map (zeroExt F m₁ n₁ m₂ n₂), ?_, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩ i j hij
    rw [zeroExt_apply]
    split_ifs with hc
    · apply hsupp A hA
      have hj := h j
      simp only [colHeight, hc.2, j.2, dite_true, Fin.eta] at hj
      show c₁ ⟨j, hc.2⟩ ≤ (i : ℕ)
      omega
    · rfl
  · rintro _ ⟨A, hA, rfl⟩ hne
    have hA0 : A ≠ 0 := by
      rintro rfl
      exact hne (map_zero _)
    calc d ≤ A.rank := hrank A hA hA0
      _ = (zeroExt F m₂ n₂ m₁ n₁ (zeroExt F m₁ n₁ m₂ n₂ A)).rank := by rw [hΨΦ A hA]
      _ ≤ (zeroExt F m₁ n₁ m₂ n₂ A).rank := rank_zeroExt_le _
  · have hinj : Function.Injective (zeroExt F m₁ n₁ m₂ n₂ ∘ₗ C.subtype) := by
      intro x y hxy
      apply Subtype.ext
      have := congrArg (zeroExt F m₂ n₂ m₁ n₁) hxy
      simpa [hΨΦ x x.2, hΨΦ y y.2] using this
    have := LinearMap.finrank_range_of_inj hinj
    rw [LinearMap.range_comp, Submodule.range_subtype] at this
    exact this

end CounterexampleEtzion
