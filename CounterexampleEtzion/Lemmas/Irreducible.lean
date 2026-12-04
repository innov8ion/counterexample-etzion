module

public import CounterexampleEtzion.Lemmas.Reduction
public import CounterexampleEtzion.Lemmas.Padding
public import CounterexampleEtzion.Lemmas.Family

@[expose] public section

/-!
# An irreducible failing pair for every distance (arXiv:2608.08478v2, Corollary 11)

Pad `𝓔_t` with empty columns, take a source among its ancestors (`Lemmas/Reduction.lean`), and
drop the empty columns of that source. The result is a Ferrers diagram with no incoming edge of
any order, and a bound-attaining code on it would be carried forward to `𝓔_t`.
-/

namespace CounterexampleEtzion

theorem colHeight_val {n : ℕ} (c : Fin n → ℕ) (j : Fin n) : colHeight c j = c j := by
  simp [colHeight]

theorem colHeight_of_le {n : ℕ} (c : Fin n → ℕ) {k : ℕ} (h : n ≤ k) : colHeight c k = 0 := by
  simp [colHeight, Nat.not_lt.mpr h]

theorem antitone_colHeight {n : ℕ} (c : Fin n → ℕ) : Antitone c ↔ Antitone (colHeight c) := by
  constructor
  · intro hc a b hab
    by_cases hb : b < n
    · have ha : a < n := lt_of_le_of_lt hab hb
      simpa [colHeight, ha, hb] using hc (show (⟨a, ha⟩ : Fin n) ≤ ⟨b, hb⟩ from hab)
    · rw [colHeight_of_le c (Nat.le_of_not_lt hb)]; exact Nat.zero_le _
  · intro h i j hij
    rw [← colHeight_val c i, ← colHeight_val c j]
    exact h hij

theorem colHeight_update {n : ℕ} (c : Fin n → ℕ) (j : Fin n) (v k : ℕ) :
    colHeight (Function.update c j v) k = if k = j then v else colHeight c k := by
  unfold colHeight
  by_cases hk : k < n
  · simp only [hk, ↓reduceDIte]
    by_cases hkj : k = j
    · subst hkj; simp
    · have : (⟨k, hk⟩ : Fin n) ≠ j := fun h => hkj (congrArg Fin.val h)
      simp [Function.update_of_ne this, hkj]
  · have : k ≠ j := fun h => hk (h ▸ j.isLt)
    simp [hk, this]

/-- The same diagram written with more columns. -/
def padTo {n : ℕ} (c : Fin n → ℕ) (N : ℕ) : Fin N → ℕ := fun j => colHeight c j

theorem colHeight_padTo {n : ℕ} (c : Fin n → ℕ) {N : ℕ} (h : n ≤ N) (k : ℕ) :
    colHeight (padTo c N) k = colHeight c k := by
  by_cases hk : k < N
  · simp [colHeight, padTo, hk]
  · rw [colHeight_of_le _ (Nat.le_of_not_lt hk), colHeight_of_le c (h.trans (Nat.le_of_not_lt hk))]

theorem dsize_padTo {n : ℕ} (c : Fin n → ℕ) (q : ℕ) : dsize (padTo c (n + q)) = dsize c := by
  unfold dsize
  rw [Fin.sum_univ_add]
  have h2 : ∑ i : Fin q, padTo c (n + q) (Fin.natAdd n i) = 0 :=
    Finset.sum_eq_zero fun i _ => colHeight_of_le c (by simp)
  rw [h2, add_zero]
  exact Finset.sum_congr rfl fun i _ => by simp [padTo, colHeight]

theorem pos_iff_lt_card {N : ℕ} (s : Fin N → ℕ) (hs : Antitone s) (j : Fin N) :
    0 < s j ↔ (j : ℕ) < (Finset.univ.filter fun i : Fin N => 0 < s i).card := by
  constructor
  · intro hj
    have hsub : Finset.Iic j ⊆ Finset.univ.filter fun i : Fin N => 0 < s i := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_lt_of_le hj (hs (Finset.mem_Iic.mp hi))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro hj
    by_contra h0
    have hsub : (Finset.univ.filter fun i : Fin N => 0 < s i) ⊆ Finset.Iio j := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_Iio]
      by_contra hle
      exact h0 (lt_of_lt_of_le hi (hs (not_lt.mp hle)))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

/-- Corollary 11, second sentence. -/
theorem exists_irreducible_not_attained (d : ℕ) (hd : 3 ≤ d) :
    ∃ (m n : ℕ) (c : Fin n → ℕ), IsFerrersDiagram m c ∧ ¬ IsReducible c d ∧
      ∀ k ∈ codeDimensions (ZMod 2) m c d, k < esBound c d := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 3 := ⟨d - 3, by omega⟩
  obtain ⟨hF, hB, hG⟩ : IsFerrersDiagram (t + 5) (diagramFamily t) ∧
      esBound (diagramFamily t) (t + 3) = 12 ∧
      IsGreatest (codeDimensions (ZMod 2) (t + 5) (diagramFamily t) (t + 3)) 11 :=
    ⟨isFerrersDiagram_diagramFamily t, esBound_diagramFamily t,
      isGreatest_codeDimensions_diagramFamily t⟩
  set c₀ := diagramFamily t with hc₀
  set p := dsize c₀ + 1 with hp
  set N := 6 + 12 * t + p with hN
  set cp : Fin N → ℕ := padTo c₀ N with hcp
  have hcpH : ∀ k, colHeight cp k = colHeight c₀ k := colHeight_padTo c₀ (by omega)
  have hcp_anti : Antitone cp := (antitone_colHeight cp).mpr (by
    rw [show colHeight cp = colHeight c₀ from funext hcpH]
    exact (antitone_colHeight c₀).mp hF.1)
  have hcp_size : dsize cp = dsize c₀ := dsize_padTo c₀ p
  -- the padded `𝓔_t` carries no bound-attaining code
  have hcp_not : ¬ esBound cp (t + 3) ∈ codeDimensions (ZMod 2) p cp (t + 3) := by
    intro h
    have h' := codeDimensions_subset_of_colHeight_eq (ZMod 2) (m₂ := t + 5) cp c₀ hcpH
      (fun j => (hF.2.1 j).2) (t + 3) h
    rw [esBound_eq_of_colHeight_eq cp c₀ hcpH, hB] at h'
    have := hG.2 h'
    omega
  obtain ⟨s, hs, hdef, hsrc, htr⟩ := exists_source (ZMod 2) (N := N) (d := t + 3) p (by omega)
    cp hcp_anti
  have hs_not : ¬ esBound s (t + 3) ∈ codeDimensions (ZMod 2) p s (t + 3) := fun h =>
    hcp_not (htr h)
  have hdef_lt : defect s (t + 3) < p := by
    have : defect cp (t + 3) ≤ dsize cp := Nat.sub_le _ _
    omega
  -- the tight form of `s`
  set n' := (Finset.univ.filter fun i : Fin N => 0 < s i).card with hn'
  have hn'_le : n' ≤ defect s (t + 3) := card_pos_le_defect s (by omega)
  have hn'N : n' < N := by omega
  have hpos : ∀ j : Fin N, 0 < s j ↔ (j : ℕ) < n' := pos_iff_lt_card s hs
  set s' : Fin n' → ℕ := fun j => s (Fin.castLE hn'N.le j) with hs'
  have hsH : ∀ k, colHeight s' k = colHeight s k := by
    intro k
    by_cases hk : k < n'
    · simp [colHeight, hk, lt_trans hk hn'N, s']
    · rw [colHeight_of_le s' (Nat.le_of_not_lt hk)]
      by_cases hkN : k < N
      · have := (hpos ⟨k, hkN⟩).not.mpr hk
        simp only [colHeight, hkN, ↓reduceDIte]
        omega
      · rw [colHeight_of_le s (Nat.le_of_not_lt hkN)]
  have hheight : ∀ j, s j ≤ p := fun j =>
    ((height_le_defect s hs (by omega) j).trans hdef_lt.le)
  have hbound : esBound s' (t + 3) = esBound s (t + 3) := esBound_eq_of_colHeight_eq s' s hsH _
  -- `s` is not empty
  have hn'pos : 0 < n' := by
    by_contra h0
    apply hs_not
    have hz : dsize s = 0 := by
      unfold dsize
      refine Finset.sum_eq_zero fun i _ => ?_
      have := (hpos i).not.mpr (by omega)
      omega
    have hb0 : esBound s (t + 3) = 0 := by
      have := esBound_le_dsize s (d := t + 3) (by omega)
      omega
    rw [hb0]
    exact ⟨⊥, fun M hM => by rw [(Submodule.mem_bot _).mp hM]; intro i j _; rfl,
      fun M hM hne => absurd ((Submodule.mem_bot _).mp hM) hne, finrank_bot _ _⟩
  have hs'_anti : Antitone s' := fun i j hij =>
    hs (show Fin.castLE hn'N.le i ≤ Fin.castLE hn'N.le j from hij)
  refine ⟨s' ⟨0, hn'pos⟩, n', s', ⟨hs'_anti, fun j => ⟨(hpos _).mpr (by simp), ?_⟩,
    ⟨⟨0, hn'pos⟩, rfl⟩⟩, ?_, ?_⟩
  · exact hs'_anti (Fin.mk_le_of_le_val (Nat.zero_le _))
  · -- irreducible
    rintro (⟨j, hj, hanti, hb⟩ | ⟨j, hanti, hb⟩ | ⟨-, hb⟩)
    · set J : Fin N := Fin.castLE hn'N.le j with hJ
      have hH : ∀ k, colHeight (Function.update s' j (s' j - 1)) k =
          colHeight (Function.update s J (s J - 1)) k := by
        intro k
        rw [colHeight_update, colHeight_update, hsH]
        rfl
      refine hsrc (Function.update s J (s J - 1)) ?_ ⟨J, Or.inl ⟨hj, rfl, ?_⟩⟩
      · rw [antitone_colHeight, ← show colHeight (Function.update s' j (s' j - 1)) = _ from
          funext hH]
        exact (antitone_colHeight _).mp hanti
      · rw [← esBound_eq_of_colHeight_eq _ _ hH, hb, hbound]
    · set J : Fin N := Fin.castLE hn'N.le j with hJ
      have hH : ∀ k, colHeight (Function.update s' j (s' j + 1)) k =
          colHeight (Function.update s J (s J + 1)) k := by
        intro k
        rw [colHeight_update, colHeight_update, hsH]
        rfl
      refine hsrc (Function.update s J (s J + 1)) ?_ ⟨J, Or.inr ⟨rfl, ?_⟩⟩
      · rw [antitone_colHeight, ← show colHeight (Function.update s' j (s' j + 1)) = _ from
          funext hH]
        exact (antitone_colHeight _).mp hanti
      · rw [← esBound_eq_of_colHeight_eq _ _ hH, hb, hbound]
    · set J : Fin N := ⟨n', hn'N⟩ with hJ
      have hsJ : s J = 0 := by
        have := (hpos J).not.mpr (lt_irrefl _)
        omega
      have hH : ∀ k, colHeight (Fin.snoc s' 1 : Fin (n' + 1) → ℕ) k =
          colHeight (Function.update s J (s J + 1)) k := by
        intro k
        rw [colHeight_update, hsJ]
        by_cases hk : k < n'
        · have hne : k ≠ n' := by omega
          have : (⟨k, by omega⟩ : Fin (n' + 1)) = Fin.castSucc ⟨k, hk⟩ := rfl
          simp only [colHeight, show k < n' + 1 by omega, ↓reduceDIte, this, Fin.snoc_castSucc]
          simp [hJ, hne, lt_trans hk hn'N, s']
        · by_cases hk' : k = n'
          · subst hk'
            have : (⟨n', by omega⟩ : Fin (n' + 1)) = Fin.last n' := rfl
            simp [colHeight, this, hJ]
          · rw [colHeight_of_le _ (by omega : n' + 1 ≤ k), ← hsH,
              colHeight_of_le s' (Nat.le_of_not_lt hk)]
            simp [hJ, hk']
      refine hsrc (Function.update s J (s J + 1)) ?_ ⟨J, Or.inr ⟨rfl, ?_⟩⟩
      · intro a b hab
        by_cases hb' : b = J
        · by_cases ha' : a = J
          · rw [ha', hb']
          · rw [hb', Function.update_self, Function.update_of_ne ha', hsJ]
            have : (a : ℕ) < n' := by
              have hab' : (a : ℕ) ≤ (b : ℕ) := hab
              rw [hb'] at hab'
              rcases lt_or_eq_of_le (show (a : ℕ) ≤ n' from hab') with h | h
              · exact h
              · exact absurd (Fin.ext h) ha'
            exact (hpos a).mpr this
        · by_cases ha' : a = J
          · rw [Function.update_of_ne hb', ha', Function.update_self]
            have : ¬ (b : ℕ) < n' := by
              have hab' : (a : ℕ) ≤ (b : ℕ) := hab
              rw [ha'] at hab'
              have hbJ : (b : ℕ) ≠ n' := fun h => hb' (Fin.ext h)
              have : n' ≤ (b : ℕ) := hab'
              omega
            have := (hpos b).not.mpr this
            omega
          · rw [Function.update_of_ne hb', Function.update_of_ne ha']
            exact hs hab
      · rw [← esBound_eq_of_colHeight_eq _ _ hH, hb, hbound]
  · -- the bound is not attained
    rintro k ⟨C, hsupp, hrank, rfl⟩
    have hle := finrank_le_esBound_of_code (ZMod 2) s' (d := t + 3) (by omega) C hsupp hrank
    refine lt_of_le_of_ne hle fun heq => hs_not ?_
    have hmem : esBound s' (t + 3) ∈
        codeDimensions (ZMod 2) (s' ⟨0, hn'pos⟩) s' (t + 3) := ⟨C, hsupp, hrank, heq⟩
    have := codeDimensions_subset_of_colHeight_eq (ZMod 2) (m₂ := p) s' s hsH hheight (t + 3) hmem
    rwa [hbound] at this

end CounterexampleEtzion
