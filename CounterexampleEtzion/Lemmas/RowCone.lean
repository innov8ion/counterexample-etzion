module

public import CounterexampleEtzion.Lemmas.ESBound

@[expose] public section

/-!
# Row-cone propagation (arXiv:2608.08478v2, Proposition 9)

The row cone keeps the bound, and the code dimensions on `𝖱(𝒟)` at distance `d + 1` are
exactly those on `𝒟` at distance `d`: delete the top row one way (`dropTop`), lift with an
injective map into `F^b` the other way (`liftMatrix`), using `finrank_le_esBound_of_code`
for `a ≤ b`.
-/

namespace CounterexampleEtzion

theorem esCut_rowCone {n : ℕ} (c : Fin n → ℕ) (b d j : ℕ) :
    esCut (rowCone c b) (d + 1) j =
      esCut c d j + ∑ k : Fin b, if j ≤ n + (k : ℕ) then (((j : ℤ) - d + 1).toNat) else 0 := by
  unfold esCut
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [rowCone, Fin.append_left, Fin.val_castAdd]
    split_ifs <;> first | rfl | (congr 1; push_cast; ring)
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [rowCone, Fin.append_right, Fin.val_natAdd]
    split_ifs <;> first | rfl | (congr 1; push_cast; ring)

theorem esCut_rowCone_of_lt {n : ℕ} (c : Fin n → ℕ) (b d j : ℕ) (hj : j < d) :
    esCut (rowCone c b) (d + 1) j = esCut c d j := by
  rw [esCut_rowCone]
  have : ((j : ℤ) - d + 1).toNat = 0 := by omega
  simp [this]

theorem le_of_esBound_pos {n : ℕ} {c : Fin n → ℕ} {d : ℕ} (h : 0 < esBound c d) : d ≤ n := by
  by_contra hlt
  rw [not_le] at hlt
  have h0 : esCut c d n = 0 := by
    unfold esCut
    refine Finset.sum_eq_zero fun i _ => ?_
    have := i.isLt
    simp [show ¬ (n ≤ (i : ℕ)) by omega]
  have : esBound c d ≤ esCut c d n := ciInf_le (OrderBot.bddBelow _) (⟨n, hlt⟩ : Fin d)
  omega

theorem le_esCut_rowCone_self {n : ℕ} (c : Fin n → ℕ) (b d : ℕ) (hn : d ≤ n) :
    b ≤ esCut (rowCone c b) (d + 1) d := by
  rw [esCut_rowCone]
  have : ∀ k : Fin b, (if d ≤ n + (k : ℕ) then (((d : ℤ) - d + 1).toNat) else 0) = 1 := by
    intro k; simp [show d ≤ n + (k : ℕ) by omega]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

theorem esBound_rowCone_eq {n : ℕ} (c : Fin n → ℕ) (d b : ℕ) (hd : 1 ≤ d)
    (hb : b = esBound c d) (hb0 : 0 < b) :
    esBound (rowCone c b) (d + 1) = b := by
  have hn : d ≤ n := le_of_esBound_pos (hb ▸ hb0)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨j₀, hj₀⟩ := exists_eq_ciInf_of_finite (f := fun j : Fin d => esCut c d j)
  apply le_antisymm
  · refine (ciInf_le (OrderBot.bddBelow _) (Fin.castSucc j₀)).trans ?_
    simp only [Fin.val_castSucc]
    rw [esCut_rowCone_of_lt c b d j₀ j₀.isLt, hb, esBound, hj₀]
  · refine le_ciInf fun j => ?_
    rcases Nat.lt_or_ge (j : ℕ) d with h | h
    · rw [esCut_rowCone_of_lt c b d j h, hb]
      exact ciInf_le (OrderBot.bddBelow _) (⟨j, h⟩ : Fin d)
    · have : (j : ℕ) = d := by have := j.isLt; omega
      rw [this]
      exact le_esCut_rowCone_self c b d hn

/-- `dropTop` as a linear map. -/
def dropTopLin (F : Type*) [Field F] (m n b : ℕ) :
    Matrix (Fin (m + 1)) (Fin (n + b)) F →ₗ[F] Matrix (Fin m) (Fin n) F where
  toFun := dropTop
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem padLin_injective (F : Type*) [Field F] {k b : ℕ} (h : k ≤ b) :
    Function.Injective (Function.ExtendByZero.linearMap F (Fin.castLE h)) := by
  intro x y hxy
  funext i
  have := congrFun hxy (Fin.castLE h i)
  simpa only [Function.ExtendByZero.linearMap_apply,
    (Fin.castLE_injective h).extend_apply] using this

/-- The row-cone lift as a linear map, for a chosen linear `φ` into `F^b`. -/
def liftLin {F : Type*} [Field F] {m n b : ℕ} {V : Type*} [AddCommGroup V] [Module F V]
    (ψ : V →ₗ[F] Matrix (Fin m) (Fin n) F) (φ : V →ₗ[F] (Fin b → F)) :
    V →ₗ[F] Matrix (Fin (m + 1)) (Fin (n + b)) F where
  toFun x := liftMatrix (ψ x) (φ x)
  map_add' x y := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;>
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [liftMatrix]
  map_smul' r x := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;>
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [liftMatrix]

theorem rowCone_castAdd {n : ℕ} (c : Fin n → ℕ) (b : ℕ) (j : Fin n) :
    rowCone c b (Fin.castAdd b j) = c j + 1 := by
  simp [rowCone]

theorem rowCone_natAdd {n : ℕ} (c : Fin n → ℕ) (b : ℕ) (j : Fin b) :
    rowCone c b (Fin.natAdd n j) = 1 := by
  simp [rowCone]

-- `hb0` is part of the pinned statement (the paper's hypotheses); this half does not need it.
set_option linter.unusedVariables false in
theorem codeDimensions_rowCone (F : Type*) [Field F] (m : ℕ) {n : ℕ} (c : Fin n → ℕ)
    (d b : ℕ) (hd : 1 ≤ d) (hb : b = esBound c d) (hb0 : 0 < b) :
    codeDimensions F (m + 1) (rowCone c b) (d + 1) = codeDimensions F m c d := by
  ext k
  constructor
  · rintro ⟨C', hsupp', hrank', rfl⟩
    set f := (dropTopLin F m n b).domRestrict C'
    have hN : ∀ x ∈ C', ∀ (i : Fin m) (j : Fin b), x i.succ (Fin.natAdd n j) = 0 :=
      fun x hx i j => hsupp' x hx _ _ (by rw [rowCone_natAdd]; simp)
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨x, hx⟩ h0
      by_contra hne
      have hx0 : x ≠ 0 := fun h => hne (Subtype.ext h)
      have h1 := hrank' x hx hx0
      have h2 := rank_le_rank_dropTop_add_one x (hN x hx)
      have h3 : dropTop x = 0 := h0
      rw [h3, Matrix.rank_zero] at h2
      omega
    refine ⟨LinearMap.range f, ?_, ?_, LinearMap.finrank_range_of_inj hinj⟩
    · rintro M ⟨⟨x, hx⟩, rfl⟩ i j hij
      exact hsupp' x hx i.succ (Fin.castAdd b j) (by rw [rowCone_castAdd]; simp; omega)
    · rintro M ⟨⟨x, hx⟩, rfl⟩ hM
      have hx0 : x ≠ 0 := by
        rintro rfl; exact hM (by ext; rfl)
      have h1 := hrank' x hx hx0
      have h2 := rank_le_rank_dropTop_add_one x (hN x hx)
      change d ≤ (dropTop x).rank
      omega
  · rintro ⟨C, hsupp, hrank, rfl⟩
    have hle : Module.finrank F C ≤ b :=
      hb ▸ finrank_le_esBound_of_code F c hd C hsupp hrank
    set φ : C →ₗ[F] (Fin b → F) :=
      Function.ExtendByZero.linearMap F (Fin.castLE hle) ∘ₗ
        (Module.finBasis F C).equivFun.toLinearMap
    have hφ : Function.Injective φ :=
      (padLin_injective F hle).comp (Module.finBasis F C).equivFun.injective
    set L := liftLin C.subtype φ
    have hL : Function.Injective L := by
      intro x y hxy
      have := congrArg dropTop hxy
      simp only [L, liftLin, LinearMap.coe_mk, AddHom.coe_mk, dropTop_liftMatrix] at this
      exact Subtype.ext this
    refine ⟨LinearMap.range L, ?_, ?_, LinearMap.finrank_range_of_inj hL⟩
    · rintro N ⟨⟨M, hM⟩, rfl⟩ i j hij
      revert hij
      refine Fin.cases ?_ (fun i' => ?_) i <;>
        refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> intro hij
      · simp [rowCone_castAdd] at hij
      · simp [rowCone_natAdd] at hij
      · rw [rowCone_castAdd] at hij
        simp only [L, liftLin, LinearMap.coe_mk, AddHom.coe_mk, liftMatrix, Matrix.of_apply,
          Fin.cases_succ, Fin.append_left]
        exact hsupp M hM i' k (by simp at hij; omega)
      · simp [L, liftLin, liftMatrix]
    · rintro N ⟨⟨M, hM⟩, rfl⟩ hN
      have hM0 : (⟨M, hM⟩ : C) ≠ 0 := by
        rintro h; exact hN (by rw [h, map_zero])
      have hv : φ ⟨M, hM⟩ ≠ 0 := fun h => hM0 (hφ (by rw [h, map_zero]))
      have h1 := hrank M hM (fun h => hM0 (Subtype.ext h))
      have h2 := rank_liftMatrix_ge M (φ ⟨M, hM⟩) hv
      change d + 1 ≤ (liftMatrix M (φ ⟨M, hM⟩)).rank
      omega

end CounterexampleEtzion
