module

public import CounterexampleEtzion.Lemmas.RankFacts

@[expose] public section

/-!
# The Etzion–Silberstein bound

[Etzion–Silberstein 2009, Theorem 1], cited in arXiv:2608.08478v2, Section 2. For `j < d`,
restricting a code to the positions left after deleting the first `j` columns and the first
`d - 1 - j` rows is injective, since a matrix vanishing there has rank at most `d - 1`; and
those positions number at most `esCut c d j`.
-/

namespace CounterexampleEtzion

theorem card_filter_fin_val_lt_le (n j : ℕ) :
    (Finset.univ.filter fun k : Fin n => (k : ℕ) < j).card ≤ j := by
  rw [Fin.card_filter_val_lt]; exact min_le_right _ _

/-- The positions kept by the `j`-th cut. -/
def esPositions {m n : ℕ} (c : Fin n → ℕ) (d j : ℕ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p => j ≤ (p.2 : ℕ) ∧ d - 1 - j ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < c p.2

theorem card_esPositions_le {m n : ℕ} (c : Fin n → ℕ) (d j : ℕ) (hj : j < d) :
    (esPositions (m := m) c d j).card ≤ esCut c d j := by
  classical
  unfold esPositions esCut
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : j ≤ (k : ℕ)
  · simp only [hk, true_and, ite_true]
    rw [← Finset.card_filter]
    have h1 : ((Finset.univ.filter fun i : Fin m => d - 1 - j ≤ (i : ℕ) ∧ (i : ℕ) < c k).map
        Fin.valEmbedding) ⊆ Finset.Ico (d - 1 - j) (c k) := by
      intro x hx
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply] at hx
      obtain ⟨i, ⟨h2, h3⟩, rfl⟩ := hx
      exact Finset.mem_Ico.mpr ⟨h2, h3⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_map, Nat.card_Ico] at h2
    refine h2.trans ?_
    omega
  · simp [hk]


/-- A matrix supported on `c` that vanishes on the kept positions of the `j`-th cut has rank
at most `d - 1`. -/
theorem rank_le_of_vanish {F : Type*} [Field F] {m n : ℕ} (c : Fin n → ℕ) (d j : ℕ)
    (hj : j < d) (M : Matrix (Fin m) (Fin n) F) (hM : SupportedOn c M)
    (hP : ∀ p ∈ esPositions (m := m) c d j, M p.1 p.2 = 0) : M.rank ≤ d - 1 := by
  classical
  set A : Matrix (Fin m) (Fin n) F := Matrix.of fun i k => if (k : ℕ) < j then M i k else 0
  have hMAB : M = A + (M - A) := by abel
  have hA : A.rank ≤ j := by
    refine (rank_le_card_of_cols A (Finset.univ.filter fun k : Fin n => (k : ℕ) < j)
      fun k hk i => ?_).trans (card_filter_fin_val_lt_le n j)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp [A, hk]
  have hB : (M - A).rank ≤ d - 1 - j := by
    refine (rank_le_card_of_rows (M - A) (Finset.univ.filter fun i : Fin m => (i : ℕ) < d - 1 - j)
      fun i hi k => ?_).trans (card_filter_fin_val_lt_le m _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    by_cases hk : (k : ℕ) < j
    · simp [A, hk]
    · simp only [Matrix.sub_apply, A, Matrix.of_apply, hk, ite_false, sub_zero]
      by_cases hc : (i : ℕ) < c k
      · exact hP (i, k) (by simp [esPositions]; omega)
      · exact hM i k (by omega)
  rw [hMAB]
  exact (rank_add_le_add _ _).trans (by omega)

/-- The `j`-th cut bound. -/
theorem finrank_le_esCut (F : Type*) [Field F] {m n : ℕ} (c : Fin n → ℕ) {d : ℕ} (j : ℕ)
    (hj : j < d) (C : Submodule F (Matrix (Fin m) (Fin n) F))
    (hsupp : ∀ M ∈ C, SupportedOn c M) (hrank : MinRankAtLeast C d) :
    Module.finrank F C ≤ esCut c d j := by
  classical
  let P := esPositions (m := m) c d j
  let φ : C →ₗ[F] (P → F) :=
    { toFun := fun M p => (M : Matrix (Fin m) (Fin n) F) p.1.1 p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro M hM
    rw [LinearMap.mem_ker] at hM
    by_contra hne
    have hne' : (M : Matrix (Fin m) (Fin n) F) ≠ 0 := fun h => hne (Subtype.ext h)
    have h1 := hrank M M.2 hne'
    have h2 := rank_le_of_vanish c d j hj (M : Matrix (Fin m) (Fin n) F) (hsupp M M.2)
      fun p hp => congr_fun hM ⟨p, hp⟩
    omega
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  exact this.trans (card_esPositions_le c d j hj)

/-- The Etzion–Silberstein bound, over any field and for any column heights. -/
theorem finrank_le_esBound_of_code (F : Type*) [Field F] {m n : ℕ} (c : Fin n → ℕ) {d : ℕ}
    (hd : 1 ≤ d) (C : Submodule F (Matrix (Fin m) (Fin n) F))
    (hsupp : ∀ M ∈ C, SupportedOn c M) (hrank : MinRankAtLeast C d) :
    Module.finrank F C ≤ esBound c d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact le_ciInf fun j => finrank_le_esCut F c j j.2 C hsupp hrank

end CounterexampleEtzion
