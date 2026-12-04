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

/-! ### The bound and its cuts -/

theorem esBound_le_esCut {n : ℕ} (c : Fin n → ℕ) {d j : ℕ} (hj : j < d) :
    esBound c d ≤ esCut c d j :=
  ciInf_le (OrderBot.bddBelow _) (⟨j, hj⟩ : Fin d)

theorem exists_esCut_eq_esBound {n : ℕ} (c : Fin n → ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∃ j, j < d ∧ esCut c d j = esBound c d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun j : Fin d => esCut c d j)
  exact ⟨j, j.2, hj⟩

theorem esCut_mono {n : ℕ} {c c' : Fin n → ℕ} (h : ∀ i, c i ≤ c' i) (d j : ℕ) :
    esCut c d j ≤ esCut c' d j := by
  unfold esCut
  refine Finset.sum_le_sum fun i _ => ?_
  have := h i
  split_ifs <;> omega

/-- The bound is monotone in the heights. -/
theorem esBound_mono {n : ℕ} {c c' : Fin n → ℕ} (h : ∀ i, c i ≤ c' i) {d : ℕ} (hd : 1 ≤ d) :
    esBound c d ≤ esBound c' d := by
  obtain ⟨j, hj, hjc⟩ := exists_esCut_eq_esBound c' hd
  exact (esBound_le_esCut c hj).trans ((esCut_mono h d j).trans hjc.le)

/-- One more cell raises a cut by at most `1`. -/
theorem esCut_update_succ_le {n : ℕ} (c : Fin n → ℕ) (j : Fin n) (d k : ℕ) :
    esCut (Function.update c j (c j + 1)) d k ≤ esCut c d k + 1 := by
  unfold esCut
  have h1 : (∑ i : Fin n, if i = j then 1 else 0) = 1 := by simp
  calc _ ≤ ∑ i : Fin n, ((if k ≤ (i : ℕ) then ((c i : ℤ) - d + k + 1).toNat else 0) +
          if i = j then 1 else 0) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, ite_true]
          split_ifs <;> omega
        · simp [hij]
    _ = _ := by rw [Finset.sum_add_distrib, h1]

theorem le_update_succ {n : ℕ} (c : Fin n → ℕ) (j : Fin n) :
    ∀ i, c i ≤ Function.update c j (c j + 1) i := by
  intro i
  by_cases hij : i = j
  · subst hij; simp
  · simp [Function.update_of_ne hij]

/-- One more cell raises the bound by at most `1`; with `esBound_mono`, by `0` or `1`
(arXiv:2604.27868v1, Proposition 3.1, the first claim). -/
theorem esBound_update_succ_le {n : ℕ} (c : Fin n → ℕ) (j : Fin n) {d : ℕ} (hd : 1 ≤ d) :
    esBound (Function.update c j (c j + 1)) d ≤ esBound c d + 1 := by
  obtain ⟨k, hk, hkc⟩ := exists_esCut_eq_esBound c hd
  exact (esBound_le_esCut _ hk).trans ((esCut_update_succ_le c j d k).trans (by omega))

/-! ### Size, and the bound on the order (for `d ≥ 2`) -/

/-- The number of cells. -/
def dsize {n : ℕ} (c : Fin n → ℕ) : ℕ := ∑ i, c i

theorem dsize_update {n : ℕ} (c : Fin n → ℕ) (j : Fin n) (v : ℕ) :
    dsize (Function.update c j v) + c j = dsize c + v := by
  simp only [dsize]
  rw [Finset.sum_update_of_mem (Finset.mem_univ j)]
  have := Finset.add_sum_erase Finset.univ c (Finset.mem_univ j)
  rw [Finset.sdiff_singleton_eq_erase]
  omega

/-- The first cut leaves out at least one cell of every nonempty column (`d ≥ 2`). -/
theorem esCut_zero_add_card_le {n : ℕ} (c : Fin n → ℕ) {d : ℕ} (hd : 2 ≤ d) :
    esCut c d 0 + (Finset.univ.filter fun i : Fin n => 0 < c i).card ≤ dsize c := by
  unfold esCut dsize
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs <;> push_cast <;> omega

/-- The last cut leaves out the first column (`d ≥ 2`). -/
theorem esCut_last_add_le {n : ℕ} (c : Fin n → ℕ) {d : ℕ} (hd : 2 ≤ d) (j₀ : Fin n)
    (hj₀ : (j₀ : ℕ) = 0) : esCut c d (d - 1) + c j₀ ≤ dsize c := by
  unfold esCut dsize
  have h1 : c j₀ = ∑ i : Fin n, if i = j₀ then c i else 0 := by simp
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hij : i = j₀
  · subst hij
    have : ¬ (d - 1 ≤ (i : ℕ)) := by omega
    simp [this]
  · simp only [hij, ite_false, add_zero]
    split_ifs <;> omega

/-- For `d ≥ 2` the bound is at most the number of cells. -/
theorem esBound_le_dsize {n : ℕ} (c : Fin n → ℕ) {d : ℕ} (hd : 2 ≤ d) : esBound c d ≤ dsize c :=
  (esBound_le_esCut c (by omega : 0 < d)).trans
    (le_trans (Nat.le_add_right _ _) (esCut_zero_add_card_le c hd))

/-- The defect `|𝒟| − ν_min(𝒟, d)`. -/
noncomputable def defect {n : ℕ} (c : Fin n → ℕ) (d : ℕ) : ℕ := dsize c - esBound c d

/-- For `d ≥ 2`, the number of nonempty columns is at most the defect. -/
theorem card_pos_le_defect {n : ℕ} (c : Fin n → ℕ) {d : ℕ} (hd : 2 ≤ d) :
    (Finset.univ.filter fun i : Fin n => 0 < c i).card ≤ defect c d := by
  have h1 := esBound_le_esCut c (by omega : 0 < d)
  have h2 := esCut_zero_add_card_le c hd
  unfold defect
  omega

/-- For `d ≥ 2`, every height is at most the defect. -/
theorem height_le_defect {n : ℕ} (c : Fin n → ℕ) (hc : Antitone c) {d : ℕ} (hd : 2 ≤ d)
    (j : Fin n) : c j ≤ defect c d := by
  have hn : 0 < n := j.pos
  have h1 := esBound_le_esCut c (by omega : d - 1 < d)
  have h2 := esCut_last_add_le c hd ⟨0, hn⟩ rfl
  have h3 : c j ≤ c ⟨0, hn⟩ := hc (Fin.mk_le_of_le_val (Nat.zero_le _))
  unfold defect
  omega

/-- For `d ≥ 2`, the number of cells is at most the square of the defect. -/
theorem dsize_le_defect_sq {n : ℕ} (c : Fin n → ℕ) (hc : Antitone c) {d : ℕ} (hd : 2 ≤ d) :
    dsize c ≤ defect c d * defect c d := by
  have h1 : dsize c = ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < c i), c i := by
    unfold dsize
    refine (Finset.sum_filter_of_ne fun i _ hi => Nat.pos_of_ne_zero hi).symm
  rw [h1]
  refine (Finset.sum_le_card_nsmul _ _ (defect c d) fun i _ => height_le_defect c hc hd i).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_pos_le_defect c hd)

/-! ### Transport of bound-attaining codes along an edge (Couvée–Neri, Proposition 3.1) -/

/-- arXiv:2604.27868v1, Proposition 3.1 (1): a code attaining the bound of a smaller diagram
with the same bound attains the bound of the larger one. -/
theorem attains_of_le {F : Type*} [Field F] {m n d : ℕ} (c' c : Fin n → ℕ)
    (hle : ∀ i, c' i ≤ c i) (hb : esBound c' d = esBound c d)
    (h : esBound c' d ∈ codeDimensions F m c' d) : esBound c d ∈ codeDimensions F m c d := by
  obtain ⟨C, hs, hr, hk⟩ := h
  exact ⟨C, fun M hM i j hij => hs M hM i j ((hle j).trans hij), hr, hk.trans hb⟩

/-- One linear condition costs at most one dimension. -/
theorem finrank_le_finrank_inf_ker_add_one {F : Type*} [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (C : Submodule F V) (φ : V →ₗ[F] F) :
    finrank F C ≤ finrank F (C ⊓ LinearMap.ker φ : Submodule F V) + 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (φ ∘ₗ C.subtype)
  have h2 : finrank F (LinearMap.range (φ ∘ₗ C.subtype)) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range (φ ∘ₗ C.subtype))
    simpa using this
  have h3 : finrank F (LinearMap.ker (φ ∘ₗ C.subtype)) =
      finrank F (C ⊓ LinearMap.ker φ : Submodule F V) := by
    rw [LinearMap.ker_comp, ← Submodule.finrank_map_subtype_eq C, Submodule.map_comap_subtype]
  omega

/-- arXiv:2604.27868v1, Proposition 3.1 (2): when removing a cell lowers the bound by one, the
members of a bound-attaining code that vanish at that cell attain the bound of the smaller
diagram. -/
theorem attains_remove_cell {F : Type*} [Field F] {m n d : ℕ} (hd : 1 ≤ d) (c : Fin n → ℕ)
    (j : Fin n) (hb : esBound c d = esBound (Function.update c j (c j - 1)) d + 1)
    (h : esBound c d ∈ codeDimensions F m c d) :
    esBound (Function.update c j (c j - 1)) d ∈
      codeDimensions F m (Function.update c j (c j - 1)) d := by
  obtain ⟨C, hs, hr, hk⟩ := h
  let φ : Matrix (Fin m) (Fin n) F →ₗ[F] F :=
    if hlt : c j - 1 < m then Matrix.entryLinearMap F F ⟨c j - 1, hlt⟩ j else 0
  refine ⟨C ⊓ LinearMap.ker φ, ?_, fun M hM => hr M hM.1, ?_⟩
  · rintro M ⟨hM, hker⟩ i j' hij
    by_cases hjj : j' = j
    · subst hjj
      rw [Function.update_self] at hij
      rcases Nat.eq_or_lt_of_le hij with heq | hlt
      · have hlt' : c j' - 1 < m := heq ▸ i.isLt
        have hφ : φ M = M ⟨c j' - 1, hlt'⟩ j' := by simp [φ, hlt']
        have hi : i = ⟨c j' - 1, hlt'⟩ := Fin.ext heq.symm
        rw [hi, ← hφ]
        exact hker
      · exact hs M hM i j' (by omega)
    · rw [Function.update_of_ne hjj] at hij
      exact hs M hM i j' hij
  · have hsupp : ∀ M ∈ (C ⊓ LinearMap.ker φ : Submodule F _),
        SupportedOn (Function.update c j (c j - 1)) M := by
      rintro M ⟨hM, hker⟩ i j' hij
      by_cases hjj : j' = j
      · subst hjj
        rw [Function.update_self] at hij
        rcases Nat.eq_or_lt_of_le hij with heq | hlt
        · have hlt' : c j' - 1 < m := heq ▸ i.isLt
          have hφ : φ M = M ⟨c j' - 1, hlt'⟩ j' := by simp [φ, hlt']
          have hi : i = ⟨c j' - 1, hlt'⟩ := Fin.ext heq.symm
          rw [hi, ← hφ]
          exact hker
        · exact hs M hM i j' (by omega)
      · rw [Function.update_of_ne hjj] at hij
        exact hs M hM i j' hij
    have hup := finrank_le_esBound_of_code F (Function.update c j (c j - 1)) hd
      (C ⊓ LinearMap.ker φ) hsupp (fun M hM => hr M hM.1)
    have hlow := finrank_le_finrank_inf_ker_add_one C φ
    omega

/-! ### Edges and sources -/

/-- `Inc d c' c`: the diagrams `c'` and `c` differ in one cell and the edge points from `c'`
to `c` (arXiv:2604.27868v1, Definition 3.2). Both are written with the same number of columns. -/
def Inc {N : ℕ} (d : ℕ) (c' c : Fin N → ℕ) : Prop :=
  ∃ j, (0 < c j ∧ c' = Function.update c j (c j - 1) ∧ esBound c' d = esBound c d) ∨
    (c' = Function.update c j (c j + 1) ∧ esBound c' d = esBound c d + 1)

/-- A bound-attaining code is carried along an edge (arXiv:2604.27868v1, Proposition 3.1). -/
theorem attains_of_inc {F : Type*} [Field F] {m N d : ℕ} (hd : 1 ≤ d) {c' c : Fin N → ℕ}
    (h : Inc d c' c) (ha : esBound c' d ∈ codeDimensions F m c' d) :
    esBound c d ∈ codeDimensions F m c d := by
  obtain ⟨j, ⟨-, rfl, hb⟩ | ⟨rfl, hb⟩⟩ := h
  · refine attains_of_le _ c (fun i => ?_) hb ha
    by_cases hij : i = j
    · subst hij; simp
    · simp [Function.update_of_ne hij]
  · have hc : c = Function.update (Function.update c j (c j + 1)) j
        (Function.update c j (c j + 1) j - 1) := by simp
    have := attains_remove_cell (F := F) (m := m) hd (Function.update c j (c j + 1)) j
      (by rw [← hc]; exact hb) ha
    rwa [← hc] at this

/-- The measure that decreases along every edge taken backwards. -/
noncomputable def mu {N : ℕ} (c : Fin N → ℕ) (d : ℕ) : ℕ :=
  defect c d * (defect c d * defect c d + 1) + (defect c d * defect c d - dsize c)

/-- Along an edge taken backwards the defect does not rise. -/
theorem defect_le_of_inc {N d : ℕ} {c' c : Fin N → ℕ} (h : Inc d c' c) :
    defect c' d ≤ defect c d := by
  obtain ⟨j, ⟨hpos, rfl, hb⟩ | ⟨rfl, hb⟩⟩ := h
  · have := dsize_update c j (c j - 1)
    unfold defect
    omega
  · have := dsize_update c j (c j + 1)
    unfold defect
    omega

/-- Along an edge taken backwards, `mu` drops: either the defect drops, or it stays and the
number of cells rises, which the square of the defect bounds. -/
theorem mu_lt_of_inc {N d : ℕ} (hd : 2 ≤ d) {c' c : Fin N → ℕ} (hc' : Antitone c')
    (hc : Antitone c) (h : Inc d c' c) : mu c' d < mu c d := by
  obtain ⟨j, ⟨hpos, rfl, hb⟩ | ⟨rfl, hb⟩⟩ := h
  · have h1 := dsize_update c j (c j - 1)
    have h2 := height_le_defect c hc hd j
    have h3 := esBound_le_dsize c hd
    have ha : defect c d = defect (Function.update c j (c j - 1)) d + 1 := by
      unfold defect at h2 ⊢
      omega
    unfold mu
    rw [ha]
    generalize defect (Function.update c j (c j - 1)) d = a
    have : a * (a * a + 1) + a * a < (a + 1) * ((a + 1) * (a + 1) + 1) := by nlinarith
    have h4 : a * a - dsize (Function.update c j (c j - 1)) ≤ a * a := Nat.sub_le _ _
    omega
  · have h1 := dsize_update c j (c j + 1)
    have h2 := dsize_le_defect_sq _ hc' hd
    have ha : defect (Function.update c j (c j + 1)) d = defect c d := by
      unfold defect
      omega
    unfold mu
    rw [ha] at h2 ⊢
    generalize defect c d * defect c d = q at h2 ⊢
    omega

/-- Every diagram has an ancestor (possibly itself) with no incoming edge, of no larger defect,
from which bound-attaining codes are carried forward to it. -/
theorem exists_source (F : Type*) [Field F] {N d : ℕ} (m : ℕ) (hd : 2 ≤ d) :
    ∀ c : Fin N → ℕ, Antitone c → ∃ s : Fin N → ℕ, Antitone s ∧ defect s d ≤ defect c d ∧
      (∀ s', Antitone s' → ¬ Inc d s' s) ∧
      (esBound s d ∈ codeDimensions F m s d → esBound c d ∈ codeDimensions F m c d) := by
  intro c
  induction' hk : mu c d using Nat.strong_induction_on with k ih generalizing c
  intro hc
  by_cases h : ∃ c', Antitone c' ∧ Inc d c' c
  · obtain ⟨c', hc', hinc⟩ := h
    have hlt : mu c' d < k := hk ▸ mu_lt_of_inc hd hc' hc hinc
    obtain ⟨s, hs, hdef, hsrc, htr⟩ := ih _ hlt c' rfl hc'
    exact ⟨s, hs, hdef.trans (defect_le_of_inc hinc), hsrc,
      fun ha => attains_of_inc (by omega) hinc (htr ha)⟩
  · exact ⟨c, hc, le_rfl, fun s' hs' hinc => h ⟨s', hs', hinc⟩, id⟩

end CounterexampleEtzion
