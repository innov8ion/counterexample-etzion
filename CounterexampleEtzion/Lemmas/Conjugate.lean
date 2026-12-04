module

public import Mathlib
public import CounterexampleEtzion.Defs

@[expose] public section

/-!
# The transposed (conjugate) diagram

For nonincreasing heights, `i < conj r ↔ r < c i`, so transposition maps codes supported on
`c` to codes supported on `conjugateDiagram m c` and back, keeping rank; and the cuts satisfy
`esCut (conj) d (d - 1 - j) = esCut c d j`, so the bounds agree.
-/

namespace CounterexampleEtzion

theorem lt_conjugateDiagram_iff {n m : ℕ} {c : Fin n → ℕ} (hc : Antitone c) (r : Fin m)
    (i : Fin n) : (i : ℕ) < conjugateDiagram m c r ↔ (r : ℕ) < c i := by
  open Finset in
  unfold conjugateDiagram
  set S := (univ : Finset (Fin n)).filter fun j => (r : ℕ) < c j
  constructor
  · intro h
    by_contra hni
    have hsub : S ⊆ (univ : Finset (Fin n)).filter fun j => (j : ℕ) < (i : ℕ) := by
      intro j hj
      simp only [S, mem_filter, mem_univ, true_and] at hj ⊢
      by_contra hji
      exact hni (lt_of_lt_of_le hj (hc (Fin.le_iff_val_le_val.2 (not_lt.1 hji))))
    have := card_le_card hsub
    rw [Fin.card_filter_val_lt] at this
    omega
  · intro h
    have hsub : Finset.filter (fun j : Fin n => (j : ℕ) < (i : ℕ) + 1) univ ⊆ S := by
      intro j hj
      simp only [S, mem_filter, mem_univ, true_and] at hj ⊢
      exact lt_of_lt_of_le h (hc (Fin.le_iff_val_le_val.2 (Nat.lt_succ_iff.1 hj)))
    have := card_le_card hsub
    rw [Fin.card_filter_val_lt] at this
    have := i.isLt
    omega

section ConjugateHelpers
open Finset

theorem conjugate_toNat_eq_sum {m : ℕ} (h k : ℕ) (hh : h ≤ m) :
    ((h : ℤ) - k).toNat = ∑ r : Fin m, if k ≤ (r : ℕ) ∧ (r : ℕ) < h then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun r => if k ≤ r ∧ r < h then 1 else 0), sum_boole,
    Nat.cast_id]
  have : (range m).filter (fun r => k ≤ r ∧ r < h) = Ico k h := by
    ext r; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico]; omega

/-- `esCut` as a double sum over dots. -/
theorem esCut_eq_sum_dots {n m : ℕ} (c : Fin n → ℕ) (hcm : ∀ i, c i ≤ m) (d j : ℕ)
    (hj : j < d) :
    esCut c d j = ∑ i : Fin n, ∑ r : Fin m,
      if j ≤ (i : ℕ) ∧ d - 1 - j ≤ (r : ℕ) ∧ (r : ℕ) < c i then 1 else 0 := by
  unfold esCut
  refine sum_congr rfl fun i _ => ?_
  have e : ((c i : ℤ) - d + j + 1) = (c i : ℤ) - ((d - 1 - j : ℕ) : ℤ) := by
    push_cast [Nat.sub_sub, show j + 1 ≤ d from hj]; ring_nf; omega
  rw [e, conjugate_toNat_eq_sum (m := m) _ _ (hcm i)]
  split_ifs with hji
  · exact sum_congr rfl fun r _ => by simp only [hji, true_and]
  · simp [hji]

theorem conjugateDiagram_le {n : ℕ} (m : ℕ) (c : Fin n → ℕ) (r : Fin m) :
    conjugateDiagram m c r ≤ n := by
  unfold conjugateDiagram
  exact (card_filter_le _ _).trans (by simp)

theorem esCut_conjugateDiagram {n m : ℕ} (c : Fin n → ℕ) (hc : Antitone c)
    (hcm : ∀ i, c i ≤ m) (d j : ℕ) (hj : j < d) :
    esCut (conjugateDiagram m c) d (d - 1 - j) = esCut c d j := by
  rw [esCut_eq_sum_dots _ (conjugateDiagram_le m c) d _ (by omega),
    esCut_eq_sum_dots c hcm d j hj, sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun r _ => ?_
  have : d - 1 - (d - 1 - j) = j := by omega
  simp only [lt_conjugateDiagram_iff hc, this]
  exact if_congr ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨a, b, c⟩ => ⟨b, a, c⟩⟩ rfl rfl

/-- Transposition maps codes supported on `c` to codes supported on `c'`, keeping dimension
and minimum rank distance, when every non-dot of `c'` transposes to a non-dot of `c`. -/
theorem codeDimensions_subset_of_transpose (F : Type*) [Field F] {m n : ℕ} (c : Fin n → ℕ)
    (c' : Fin m → ℕ) (h : ∀ (r : Fin m) (i : Fin n), c' r ≤ (i : ℕ) → c i ≤ (r : ℕ))
    (d : ℕ) : codeDimensions F m c d ⊆ codeDimensions F n c' d := by
  rintro k ⟨C, hS, hd, hk⟩
  refine ⟨C.map (Matrix.transposeLinearEquiv (Fin m) (Fin n) F F).toLinearMap, ?_, ?_, ?_⟩
  · rintro _ ⟨M, hM, rfl⟩ i r hri
    exact hS M hM r i (h r i hri)
  · rintro _ ⟨M, hM, rfl⟩ hne
    have hM0 : M ≠ 0 := by
      rintro rfl
      exact hne (map_zero _)
    have := hd M hM hM0
    simpa [Matrix.transposeLinearEquiv, Matrix.rank_transpose] using this
  · rw [LinearEquiv.finrank_map_eq, hk]

end ConjugateHelpers

theorem esBound_conjugateDiagram {n m : ℕ} (c : Fin n → ℕ) (hc : Antitone c)
    (hcm : ∀ i, c i ≤ m) (d : ℕ) : esBound (conjugateDiagram m c) d = esBound c d := by
  unfold esBound
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  apply le_antisymm
  · refine le_ciInf fun j => ?_
    have := esCut_conjugateDiagram c hc hcm d j j.isLt
    exact this ▸ ciInf_le (OrderBot.bddBelow _) (⟨d - 1 - j, by omega⟩ : Fin d)
  · refine le_ciInf fun j => ?_
    have := esCut_conjugateDiagram c hc hcm d (d - 1 - j) (by omega)
    rw [show d - 1 - (d - 1 - (j : ℕ)) = j by omega] at this
    exact this.symm ▸ ciInf_le (OrderBot.bddBelow _) (⟨d - 1 - j, by omega⟩ : Fin d)

theorem codeDimensions_conjugateDiagram (F : Type*) [Field F] {n m : ℕ} (c : Fin n → ℕ)
    (hc : Antitone c) (d : ℕ) :
    codeDimensions F n (conjugateDiagram m c) d = codeDimensions F m c d := by
  apply Set.Subset.antisymm
  · refine codeDimensions_subset_of_transpose F (conjugateDiagram m c) c (fun i r hir => ?_) d
    exact not_lt.1 fun hlt => (not_lt.2 hir) ((lt_conjugateDiagram_iff hc r i).1 hlt)
  · refine codeDimensions_subset_of_transpose F c (conjugateDiagram m c) (fun r i hri => ?_) d
    exact not_lt.1 fun hlt => (not_lt.2 hri) ((lt_conjugateDiagram_iff hc r i).2 hlt)

theorem isFerrersDiagram_conjugateDiagram {n m : ℕ} {c : Fin n → ℕ}
    (h : IsFerrersDiagram m c) : IsFerrersDiagram n (conjugateDiagram m c) := by
  obtain ⟨hc, hpos, j₀, hj₀⟩ := h
  refine ⟨fun r r' hrr' => ?_, fun r => ⟨?_, conjugateDiagram_le m c r⟩, ?_⟩
  · unfold conjugateDiagram
    refine Finset.card_le_card fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_of_le_of_lt (Fin.le_iff_val_le_val.1 hrr') hj
  · unfold conjugateDiagram
    refine Finset.card_pos.2 ⟨j₀, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hj₀ ▸ r.isLt
  · have hm : 0 < m := hj₀ ▸ (hpos j₀).1
    refine ⟨⟨0, hm⟩, ?_⟩
    unfold conjugateDiagram
    rw [Finset.filter_true_of_mem fun j _ => (hpos j).1, Finset.card_univ, Fintype.card_fin]

end CounterexampleEtzion
