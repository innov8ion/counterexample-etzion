module

public import CounterexampleEtzion.Lemmas.Reduction
public import CounterexampleEtzion.Lemmas.Padding

@[expose] public section

/-!
# The diagrams the paper calls irreducible (arXiv:2608.08478v2, Introduction, Remarks 7 and 8)

For `E_n = (n - 1, …, n - 1, 1, 1)` with `n ≥ 4` and for the transposed diagram `(6, 4, 4, 4, 4)`,
all three cuts at distance `3` equal the bound. Each cell that can be removed lowers one of them,
and each cell that can be added leaves one of them unchanged, so no one-cell change satisfies
`IsReducible`. The proofs are direct from the definition; the classification of irreducible pairs
at `d = 3` (arXiv:2604.27868v1, Theorem 6.1) is not formalized.
-/

namespace CounterexampleEtzion

/-! ### Cuts under one-cell changes -/

theorem esCut_update_add {n : ℕ} (c : Fin n → ℕ) (j : Fin n) (v d k : ℕ) :
    esCut (Function.update c j v) d k +
        (if k ≤ (j : ℕ) then ((c j : ℤ) - d + k + 1).toNat else 0) =
      esCut c d k + (if k ≤ (j : ℕ) then ((v : ℤ) - d + k + 1).toNat else 0) := by
  unfold esCut
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have h : ∑ i ∈ Finset.univ.erase j,
        (if k ≤ (i : ℕ) then ((Function.update c j v i : ℤ) - d + k + 1).toNat else 0) =
      ∑ i ∈ Finset.univ.erase j, (if k ≤ (i : ℕ) then ((c i : ℤ) - d + k + 1).toNat else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h, Function.update_self]
  omega

theorem esCut_snoc {n : ℕ} (c : Fin n → ℕ) (v d k : ℕ) :
    esCut (Fin.snoc c v : Fin (n + 1) → ℕ) d k =
      esCut c d k + (if k ≤ n then ((v : ℤ) - d + k + 1).toNat else 0) := by
  unfold esCut
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

theorem esBound_eq_of_esCut_eq {n : ℕ} (c : Fin n → ℕ) {d b : ℕ} (hd : 0 < d)
    (h : ∀ k, k < d → esCut c d k = b) : esBound c d = b :=
  le_antisymm ((esBound_le_esCut c hd).trans (h 0 hd).le)
    (by have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; exact le_ciInf fun k => (h k k.2).ge)

/-- A removed cell that lowers a cut by one lowers the bound. -/
theorem esBound_update_ne_of_cut {n : ℕ} (c : Fin n → ℕ) (j : Fin n) (v : ℕ) {d k : ℕ}
    (hk : k < d) (hkj : k ≤ (j : ℕ)) (hcut : esCut c d k = esBound c d)
    (hstep : ((v : ℤ) - d + k + 1).toNat < ((c j : ℤ) - d + k + 1).toNat) :
    esBound (Function.update c j v) d ≠ esBound c d := by
  intro hb
  have h1 := esCut_update_add c j v d k
  have h2 := esBound_le_esCut (Function.update c j v) hk
  simp only [hkj, ite_true] at h1
  omega

/-- An added cell that leaves a cut unchanged does not raise the bound. -/
theorem esBound_update_ne_succ_of_cut {n : ℕ} (c : Fin n → ℕ) (j : Fin n) (v : ℕ) {d k : ℕ}
    (hk : k < d) (hcut : esCut c d k = esBound c d)
    (hstep : k ≤ (j : ℕ) → ((v : ℤ) - d + k + 1).toNat = ((c j : ℤ) - d + k + 1).toNat) :
    esBound (Function.update c j v) d ≠ esBound c d + 1 := by
  intro hb
  have h1 := esCut_update_add c j v d k
  have h2 := esBound_le_esCut (Function.update c j v) hk
  by_cases hkj : k ≤ (j : ℕ)
  · have := hstep hkj
    simp only [hkj, ite_true] at h1
    omega
  · simp only [hkj, ite_false] at h1
    omega

/-- A new column of height `1` does not raise the bound when `d ≥ 2` and cut `0` is tight. -/
theorem esBound_snoc_one_ne_succ {n : ℕ} (c : Fin n → ℕ) {d : ℕ} (hd : 2 ≤ d)
    (hcut : esCut c d 0 = esBound c d) :
    esBound (Fin.snoc c 1 : Fin (n + 1) → ℕ) d ≠ esBound c d + 1 := by
  intro hb
  have h1 := esCut_snoc c 1 d 0
  have h2 := esBound_le_esCut (Fin.snoc c 1 : Fin (n + 1) → ℕ) (d := d) (j := 0) (by omega)
  have h3 : ((1 : ℕ) : ℤ) - d + (0 : ℕ) + 1 ≤ 0 := by push_cast; omega
  simp only [Nat.zero_le, ite_true, Int.toNat_of_nonpos h3] at h1
  omega

/-! ### The family `E_n` -/

theorem diagramEn_four : diagramEn 4 = diagramE4 := by
  funext j; fin_cases j <;> rfl

theorem diagramEn_five : diagramEn 5 = diagramE5 := by
  funext j; fin_cases j <;> rfl

theorem diagramEn_six : diagramEn 6 = diagramE := by
  funext j; fin_cases j <;> rfl

theorem diagramEn_of_lt {m : ℕ} {j : Fin (m + 4)} (h : (j : ℕ) < m + 2) :
    diagramEn (m + 4) j = m + 3 := by
  unfold diagramEn
  split_ifs <;> omega

theorem diagramEn_of_ge {m : ℕ} {j : Fin (m + 4)} (h : m + 2 ≤ (j : ℕ)) :
    diagramEn (m + 4) j = 1 := by
  unfold diagramEn
  split_ifs <;> omega

theorem sum_range_ite_le (N k a : ℕ) :
    ∑ x ∈ Finset.range N, (if k ≤ x then a else 0) = (N - k) * a := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs with h
    · rw [Nat.succ_sub h, Nat.succ_mul]
    · have h1 : N - k = 0 := by omega
      have h2 : N + 1 - k = 0 := by omega
      simp [h1, h2]

theorem esCut_diagramEn (m k : ℕ) (hk : k < 3) :
    esCut (diagramEn (m + 4)) 3 k = (m + 2) * (m + 1) := by
  rw [esCut_eq_sum_range (diagramEn (m + 4)) hk (le_refl (m + 4)), Finset.sum_range_succ,
    Finset.sum_range_succ]
  have h2 : ∑ x ∈ Finset.range (m + 2), (if k ≤ x then
        ((colHeight (diagramEn (m + 4)) x : ℤ) - (3 : ℕ) + k + 1).toNat else 0) =
      ∑ x ∈ Finset.range (m + 2), (if k ≤ x then m + k + 1 else 0) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_range.mp hx
    have : colHeight (diagramEn (m + 4)) x = m + 3 := by
      have hlt : x < m + 4 := by omega
      simp only [colHeight, hlt, dite_true]
      exact diagramEn_of_lt (j := ⟨x, hlt⟩) hx'
    rw [this]
    split_ifs
    · omega
    · rfl
  have h3 : colHeight (diagramEn (m + 4)) (m + 2) = 1 := by
    have hlt : m + 2 < m + 4 := by omega
    simp only [colHeight, hlt, dite_true]
    exact diagramEn_of_ge (j := ⟨m + 2, hlt⟩) (le_refl _)
  have h4 : colHeight (diagramEn (m + 4)) (m + 2 + 1) = 1 := by
    have hlt : m + 2 + 1 < m + 4 := by omega
    simp only [colHeight, hlt, dite_true]
    exact diagramEn_of_ge (j := ⟨m + 2 + 1, hlt⟩) (Nat.le_succ _)
  rw [h2, h3, h4, sum_range_ite_le]
  interval_cases k
  · simp
  · simp; ring
  · have : m + 2 - 2 = m := by omega
    simp [this]; ring

theorem esBound_diagramEn (m : ℕ) : esBound (diagramEn (m + 4)) 3 = (m + 2) * (m + 1) :=
  esBound_eq_of_esCut_eq _ (by norm_num) fun k hk => esCut_diagramEn m k hk

/-- `E_{m+4}` is a Ferrers diagram with `m + 3` rows. -/
theorem isFerrersDiagram_diagramEn (m : ℕ) : IsFerrersDiagram (m + 3) (diagramEn (m + 4)) := by
  refine ⟨fun a b hab => ?_, fun j => ?_, ⟨⟨0, by omega⟩, diagramEn_of_lt (by simp)⟩⟩
  · have hab' : (a : ℕ) ≤ (b : ℕ) := hab
    by_cases hb : (b : ℕ) < m + 2
    · rw [diagramEn_of_lt hb, diagramEn_of_lt (by omega)]
    · rw [diagramEn_of_ge (by omega)]
      by_cases ha : (a : ℕ) < m + 2
      · rw [diagramEn_of_lt ha]; omega
      · rw [diagramEn_of_ge (by omega)]
  · by_cases hj : (j : ℕ) < m + 2
    · rw [diagramEn_of_lt hj]; omega
    · rw [diagramEn_of_ge (by omega)]; omega

/-- `(E_{m+4}, 3)` is irreducible. -/
theorem not_isReducible_diagramEn (m : ℕ) : ¬ IsReducible (diagramEn (m + 4)) 3 := by
  have hcut : ∀ k, k < 3 → esCut (diagramEn (m + 4)) 3 k = esBound (diagramEn (m + 4)) 3 :=
    fun k hk => (esCut_diagramEn m k hk).trans (esBound_diagramEn m).symm
  rintro (⟨j, -, hanti, hb⟩ | ⟨j, hanti, hb⟩ | ⟨-, hb⟩)
  · -- a removed cell
    by_cases h1 : (j : ℕ) + 1 < m + 2
    · -- the next column is taller than the lowered one
      have h := hanti (show j ≤ ⟨(j : ℕ) + 1, by omega⟩ from Nat.le_succ _)
      rw [Function.update_self, Function.update_of_ne (by
        intro h; have := congrArg Fin.val h; simp at this), diagramEn_of_lt (j := j) (by omega),
        diagramEn_of_lt (j := ⟨(j : ℕ) + 1, by omega⟩) h1] at h
      omega
    · by_cases h2 : (j : ℕ) = m + 1
      · refine esBound_update_ne_of_cut _ j _ (k := 0) (by norm_num) (Nat.zero_le _)
          (hcut 0 (by norm_num)) ?_ hb
        rw [diagramEn_of_lt (by omega)]
        omega
      · by_cases h3 : (j : ℕ) = m + 2
        · have h := hanti (show j ≤ ⟨m + 3, by omega⟩ from by
            show (j : ℕ) ≤ m + 3; omega)
          rw [Function.update_self, Function.update_of_ne (by
            intro h; have := congrArg Fin.val h; simp at this; omega),
            diagramEn_of_ge (j := j) (by omega),
            diagramEn_of_ge (j := ⟨m + 3, by omega⟩) (Nat.le_succ _)] at h
          omega
        · have hj := j.isLt
          refine esBound_update_ne_of_cut _ j _ (k := 2) (by norm_num) (by omega)
            (hcut 2 (by norm_num)) ?_ hb
          rw [diagramEn_of_ge (by omega)]
          omega
  · -- a cell added below a column
    by_cases h0 : (j : ℕ) = 0
    · exact esBound_update_ne_succ_of_cut _ j _ (k := 1) (by norm_num) (hcut 1 (by norm_num))
        (fun h => by omega) hb
    · by_cases h1 : (j : ℕ) = m + 2
      · refine esBound_update_ne_succ_of_cut _ j _ (k := 0) (by norm_num) (hcut 0 (by norm_num))
          (fun _ => ?_) hb
        rw [diagramEn_of_ge (by omega)]
        omega
      · -- the previous column is shorter than the raised one
        have hj := j.isLt
        have h := hanti (show (⟨(j : ℕ) - 1, by omega⟩ : Fin (m + 4)) ≤ j from Nat.sub_le _ _)
        rw [Function.update_self, Function.update_of_ne (by
          intro h; have := congrArg Fin.val h; simp at this; omega)] at h
        by_cases h2 : (j : ℕ) < m + 2
        · rw [diagramEn_of_lt (j := j) h2,
            diagramEn_of_lt (j := ⟨(j : ℕ) - 1, by omega⟩) (show (j : ℕ) - 1 < m + 2 by omega)] at h
          omega
        · rw [diagramEn_of_ge (j := j) (by omega),
            diagramEn_of_ge (j := ⟨(j : ℕ) - 1, by omega⟩)
              (show m + 2 ≤ (j : ℕ) - 1 by omega)] at h
          omega
  · -- a new column
    exact esBound_snoc_one_ne_succ _ (by norm_num) (hcut 0 (by norm_num)) hb

/-! ### The transposed diagram `F_6 = (6, 4, 4, 4, 4)` -/

theorem conjugateDiagram_diagramE : conjugateDiagram 5 diagramE = ![6, 4, 4, 4, 4] := by
  funext i; fin_cases i <;> rfl

theorem isFerrersDiagram_transpose : IsFerrersDiagram 6 (![6, 4, 4, 4, 4] : Fin 5 → ℕ) := by
  refine ⟨?_, by decide, by decide⟩
  intro a b h; revert a b; decide

/-- `(F_6, 3)` is irreducible. -/
theorem not_isReducible_transpose : ¬ IsReducible (![6, 4, 4, 4, 4] : Fin 5 → ℕ) 3 := by
  have hc : ∀ k, k < 3 → esCut (![6, 4, 4, 4, 4] : Fin 5 → ℕ) 3 k = 12 := by decide
  have hB : esBound (![6, 4, 4, 4, 4] : Fin 5 → ℕ) 3 = 12 :=
    esBound_eq_of_esCut_eq _ (by norm_num) hc
  have hcut : ∀ k, k < 3 → esCut (![6, 4, 4, 4, 4] : Fin 5 → ℕ) 3 k =
      esBound (![6, 4, 4, 4, 4] : Fin 5 → ℕ) 3 := fun k hk => (hc k hk).trans hB.symm
  rintro (⟨j, -, hanti, hb⟩ | ⟨j, hanti, hb⟩ | ⟨-, hb⟩)
  · fin_cases j
    · exact esBound_update_ne_of_cut _ _ _ (k := 0) (by norm_num) (Nat.zero_le _)
        (hcut 0 (by norm_num)) (by decide) hb
    · exact absurd (hanti (show (1 : Fin 5) ≤ 2 by decide)) (by decide)
    · exact absurd (hanti (show (2 : Fin 5) ≤ 3 by decide)) (by decide)
    · exact absurd (hanti (show (3 : Fin 5) ≤ 4 by decide)) (by decide)
    · exact esBound_update_ne_of_cut _ _ _ (k := 0) (by norm_num) (Nat.zero_le _)
        (hcut 0 (by norm_num)) (by decide) hb
  · fin_cases j
    · exact esBound_update_ne_succ_of_cut _ _ _ (k := 1) (by norm_num) (hcut 1 (by norm_num))
        (by decide) hb
    · exact esBound_update_ne_succ_of_cut _ _ _ (k := 2) (by norm_num) (hcut 2 (by norm_num))
        (by decide) hb
    · exact absurd (hanti (show (1 : Fin 5) ≤ 2 by decide)) (by decide)
    · exact absurd (hanti (show (2 : Fin 5) ≤ 3 by decide)) (by decide)
    · exact absurd (hanti (show (3 : Fin 5) ≤ 4 by decide)) (by decide)
  · exact esBound_snoc_one_ne_succ _ (by norm_num) (hcut 0 (by norm_num)) hb

end CounterexampleEtzion
