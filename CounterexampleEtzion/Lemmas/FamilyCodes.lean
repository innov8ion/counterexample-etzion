module

public import Mathlib
public import CounterexampleEtzion.Defs
public import CounterexampleEtzion.Lemmas.RankFacts
public import CounterexampleEtzion.Lemmas.Family

@[expose] public section

/-!
# The recursive codes after Corollary 10

`genFamily (t + 1) i` is the row-cone lift of `genFamily t i` by the standard vector `e_i` in the
twelve new columns, so the codeword with coefficients `x ≠ 0` at stage `t + 1` is the lift of the
codeword with the same coefficients at stage `t` by a nonzero vector, and its rank is one more
(`Lemmas/RankFacts.lean`). By induction from `codeE`, every stage has dimension `11` and the rank
distribution of `codeE` shifted by `t`.
-/

namespace CounterexampleEtzion

namespace FamilyCodes

/-- The codeword of stage `t` with coefficient vector `x`. -/
def famWord (t : ℕ) (x : Fin 11 → ZMod 2) :
    Matrix (Fin (t + 5)) (Fin (6 + 12 * t)) (ZMod 2) :=
  ∑ i, x i • genFamily t i

theorem famWord_apply (t : ℕ) (x : Fin 11 → ZMod 2) (r : Fin (t + 5))
    (c : Fin (6 + 12 * t)) : famWord t x r c = ∑ i, x i * genFamily t i r c := by
  simp [famWord, Matrix.sum_apply]

theorem famWord_zero (t : ℕ) : famWord t 0 = 0 := by
  simp [famWord]

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent in
theorem famWord_sub (t : ℕ) (x y : Fin 11 → ZMod 2) :
    famWord t (x - y) = famWord t x - famWord t y := by
  ext r c
  simp [famWord_apply, sub_mul, Finset.sum_sub_distrib]

theorem mem_codeFamily_iff (t : ℕ) (M : Matrix (Fin (t + 5)) (Fin (6 + 12 * t)) (ZMod 2)) :
    M ∈ codeFamily t ↔ ∃ x, famWord t x = M :=
  Submodule.mem_span_range_iff_exists_fun (ZMod 2)

/-- The new top-row vector in the twelve new columns. -/
def liftVec (x : Fin 11 → ZMod 2) : Fin 12 → ZMod 2 :=
  fun j => ∑ i, x i * if (j : ℕ) = (i : ℕ) then 1 else 0

theorem liftVec_ne_zero {x : Fin 11 → ZMod 2} (hx : x ≠ 0) : liftVec x ≠ 0 := by
  intro h
  apply hx
  funext i
  have := congr_fun h (Fin.castLE (by norm_num) i)
  rw [liftVec, Finset.sum_eq_single i] at this
  · simpa using this
  · intro b _ hb
    have : (i : ℕ) ≠ b := fun h => hb (Fin.ext h.symm)
    simp [this]
  · simp

theorem genFamily_succ_zero (t : ℕ) (i : Fin 11) (c : Fin (6 + 12 * (t + 1))) :
    genFamily (t + 1) i 0 c = if (c : ℕ) = 6 + 12 * t + i then 1 else 0 := rfl

theorem genFamily_succ_succ (t : ℕ) (i : Fin 11) (r' : Fin (t + 1 + 4))
    (c : Fin (6 + 12 * (t + 1))) :
    genFamily (t + 1) i r'.succ c =
      if h : (c : ℕ) < 6 + 12 * t then genFamily t i r' ⟨c, h⟩ else 0 := rfl

theorem famWord_succ_cast (t : ℕ) (x : Fin 11 → ZMod 2) :
    (famWord (t + 1) x).submatrix id (Fin.cast (six_add_twelve_mul t)) =
      liftMatrix (famWord t x) (liftVec x) := by
  ext r c
  refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.addCases (fun k => ?_) (fun k => ?_) c
  · simp only [Matrix.submatrix_apply, id, famWord_apply, genFamily_succ_zero]
    simp only [liftMatrix, Matrix.of_apply, Fin.cases_zero, Fin.append_left]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hk := k.isLt
    have hne : (k : ℕ) ≠ 6 + 12 * t + i := by omega
    simp [hne]
  · simp only [Matrix.submatrix_apply, id, famWord_apply, genFamily_succ_zero]
    simp only [liftMatrix, Matrix.of_apply, Fin.cases_zero, Fin.append_right, liftVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  · simp only [Matrix.submatrix_apply, id, famWord_apply, genFamily_succ_succ]
    simp only [liftMatrix, Matrix.of_apply, Fin.cases_succ, Fin.append_left, famWord_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  · simp only [Matrix.submatrix_apply, id, famWord_apply, genFamily_succ_succ]
    simp only [liftMatrix, Matrix.of_apply, Fin.cases_succ, Fin.append_right]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp

theorem rank_famWord_succ (t : ℕ) {x : Fin 11 → ZMod 2} (hx : x ≠ 0) :
    (famWord (t + 1) x).rank = (famWord t x).rank + 1 := by
  have h1 : (famWord (t + 1) x).rank = (liftMatrix (famWord t x) (liftVec x)).rank := by
    rw [← famWord_succ_cast]
    exact (Matrix.rank_submatrix _ (Equiv.refl _) (finCongr (six_add_twelve_mul t))).symm
  rw [h1]
  refine le_antisymm ?_ (rank_liftMatrix_ge _ _ (liftVec_ne_zero hx))
  have := rank_le_rank_dropTop_add_one (liftMatrix (famWord t x) (liftVec x))
    (fun i j => by simp [liftMatrix])
  rwa [dropTop_liftMatrix] at this

theorem rank_famWord (t : ℕ) {x : Fin 11 → ZMod 2} (hx : x ≠ 0) :
    (famWord t x).rank = (famWord 0 x).rank + t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [rank_famWord_succ t hx, ih]; ring

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent in
theorem eq_zero_of_rank_eq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (h : A.rank = 0) : A = 0 := by
  rw [Matrix.rank_eq_finrank_span_row, Submodule.finrank_eq_zero] at h
  ext i j
  have : A.row i ∈ Submodule.span (ZMod 2) (Set.range A.row) := Submodule.subset_span ⟨i, rfl⟩
  rw [h, Submodule.mem_bot] at this
  exact congr_fun this j

theorem rank_famWord_pos (h0 : ∀ x, x ≠ 0 → famWord 0 x ≠ 0) (t : ℕ)
    {x : Fin 11 → ZMod 2} (hx : x ≠ 0) : 0 < (famWord t x).rank := by
  rw [rank_famWord t hx]
  have : (famWord 0 x).rank ≠ 0 := fun h => h0 x hx (eq_zero_of_rank_eq_zero _ h)
  omega

theorem rank_famWord_eq_zero_iff (h0 : ∀ x, x ≠ 0 → famWord 0 x ≠ 0) (t : ℕ)
    (x : Fin 11 → ZMod 2) : (famWord t x).rank = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have := rank_famWord_pos h0 t hx
    omega
  · rintro rfl
    rw [famWord_zero, Matrix.rank_zero]

theorem famWord_injective (h0 : ∀ x, x ≠ 0 → famWord 0 x ≠ 0) (t : ℕ) :
    Function.Injective (famWord t) := by
  intro x y hxy
  have h : famWord t (x - y) = 0 := by rw [famWord_sub, hxy, sub_self]
  have := (rank_famWord_eq_zero_iff h0 t (x - y)).1 (by rw [h, Matrix.rank_zero])
  exact sub_eq_zero.1 this

theorem rankCount_codeFamily (h0 : ∀ x, x ≠ 0 → famWord 0 x ≠ 0) (t k : ℕ) :
    rankCount (codeFamily t) k =
      Nat.card {x : Fin 11 → ZMod 2 // (famWord t x).rank = k} := by
  unfold rankCount
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun x => ⟨famWord t x.1, (mem_codeFamily_iff t _).2 ⟨x.1, rfl⟩, x.2⟩) ⟨?_, ?_⟩)
  · intro a b h
    exact Subtype.ext (famWord_injective h0 t (congrArg Subtype.val h))
  · rintro ⟨M, hM, hr⟩
    obtain ⟨x, rfl⟩ := (mem_codeFamily_iff t M).1 hM
    exact ⟨⟨x, hr⟩, rfl⟩

theorem card_shift (t k : ℕ) (hk : 1 ≤ k) :
    Nat.card {x : Fin 11 → ZMod 2 // (famWord t x).rank = t + k} =
      Nat.card {x : Fin 11 → ZMod 2 // (famWord 0 x).rank = k} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  by_cases hx : x = 0
  · subst hx
    rw [famWord_zero, famWord_zero, Matrix.rank_zero, Matrix.rank_zero]
    omega
  · rw [rank_famWord t hx]
    omega

theorem card_zero (h0 : ∀ x, x ≠ 0 → famWord 0 x ≠ 0) (t : ℕ) :
    Nat.card {x : Fin 11 → ZMod 2 // (famWord t x).rank = 0} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨0, (rank_famWord_eq_zero_iff h0 t 0).2 rfl⟩, fun y => ?_⟩
  exact Subtype.ext ((rank_famWord_eq_zero_iff h0 t y.1).1 y.2)

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent in
theorem finrank_codeFamily (h0 : ∀ x, x ≠ 0 → famWord 0 x ≠ 0) (t : ℕ) :
    Module.finrank (ZMod 2) (codeFamily t) = 11 := by
  have hli : LinearIndependent (ZMod 2) (genFamily t) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have : famWord t g = famWord t 0 := by rw [famWord_zero]; exact hg
    have := famWord_injective h0 t this
    simp [this]
  rw [codeFamily, finrank_span_eq_card hli]
  simp

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent in
theorem famWord_zero_ne_zero (h : Module.finrank (ZMod 2) codeE = 11) :
    ∀ x, x ≠ 0 → famWord 0 x ≠ 0 := by
  have hli : LinearIndependent (ZMod 2) genE := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    rw [Set.finrank, Fintype.card_fin]
    exact h.symm
  intro x hx h0
  apply hx
  funext i
  exact Fintype.linearIndependent_iff.1 hli x h0 i

theorem supportedOn_span {m n : ℕ} (c : Fin n → ℕ) (g : Fin 11 → Matrix (Fin m) (Fin n) (ZMod 2))
    (hg : ∀ i, SupportedOn c (g i)) :
    ∀ M ∈ Submodule.span (ZMod 2) (Set.range g), SupportedOn c M := by
  intro M hM
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hM
  intro r j h
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  exact Finset.sum_eq_zero fun i _ => by simp [hg i r j h]

theorem supportedOn_genFamily (h : ∀ i, SupportedOn diagramE (genE i)) (t : ℕ) (i : Fin 11) :
    SupportedOn (diagramFamily t) (genFamily t i) := by
  induction t with
  | zero => rw [diagramFamily_zero]; exact h i
  | succ t ih =>
    intro r c hrc
    refine Fin.cases (fun hrc => ?_) (fun r' hrc => ?_) r hrc
    · rw [genFamily_succ_zero]
      split_ifs with h3
      · exfalso
        have hi := i.isLt
        simp only [diagramFamily, Fin.val_zero] at hrc
        split_ifs at hrc <;> omega
      · rfl
    · rw [genFamily_succ_succ]
      split_ifs with hc
      · apply ih
        simp only [diagramFamily, Fin.val_succ] at hrc ⊢
        split_ifs at hrc ⊢ <;> omega
      · rfl

end FamilyCodes

/-- Corollary 10's codes, from the distribution of `codeE` (the case `t = 0`). -/
theorem codeFamily_rank_distribution_of_base
    (hbase : (∀ M ∈ codeE, SupportedOn diagramE M) ∧ Module.finrank (ZMod 2) codeE = 11 ∧
      rankCount codeE 0 = 1 ∧ rankCount codeE 3 = 605 ∧ rankCount codeE 4 = 1098 ∧
      rankCount codeE 5 = 344) (t : ℕ) :
    (∀ M ∈ codeFamily t, SupportedOn (diagramFamily t) M) ∧
      Module.finrank (ZMod 2) (codeFamily t) = 11 ∧
      rankCount (codeFamily t) 0 = 1 ∧ rankCount (codeFamily t) (t + 3) = 605 ∧
      rankCount (codeFamily t) (t + 4) = 1098 ∧ rankCount (codeFamily t) (t + 5) = 344 := by
  obtain ⟨hsupp, hdim, -, h3, h4, h5⟩ := hbase
  have h0 := FamilyCodes.famWord_zero_ne_zero hdim
  have hgen : ∀ i, SupportedOn diagramE (genE i) :=
    fun i => hsupp _ (Submodule.subset_span ⟨i, rfl⟩)
  have hbaseCount : ∀ k, rankCount codeE k =
      Nat.card {x : Fin 11 → ZMod 2 // (FamilyCodes.famWord 0 x).rank = k} :=
    fun k => FamilyCodes.rankCount_codeFamily h0 0 k
  refine ⟨FamilyCodes.supportedOn_span _ _ (FamilyCodes.supportedOn_genFamily hgen t),
    FamilyCodes.finrank_codeFamily h0 t, ?_, ?_, ?_, ?_⟩
  · rw [FamilyCodes.rankCount_codeFamily h0, FamilyCodes.card_zero h0]
  · rw [FamilyCodes.rankCount_codeFamily h0,
      FamilyCodes.card_shift t 3 (by norm_num),
      ← hbaseCount, h3]
  · rw [FamilyCodes.rankCount_codeFamily h0,
      FamilyCodes.card_shift t 4 (by norm_num),
      ← hbaseCount, h4]
  · rw [FamilyCodes.rankCount_codeFamily h0,
      FamilyCodes.card_shift t 5 (by norm_num),
      ← hbaseCount, h5]

end CounterexampleEtzion
