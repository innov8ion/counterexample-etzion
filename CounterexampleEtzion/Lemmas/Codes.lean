module

public import Mathlib
public import CounterexampleEtzion.Defs

@[expose] public section

/-!
# Codes on the diagram `E`: block structure, rank obstructions and equivalences

A matrix supported on `E = (5, 5, 5, 5, 1, 1)` has the block form of arXiv:2608.08478v2,
equation (1): a top row with a four-entry part `top` and a two-entry tail (entries `(0, 4)` and
`(0, 5)`), above a `4 × 4` block `bottom` and a zero block.
-/

namespace CounterexampleEtzion

open Matrix

/- The generic instance `instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent` produces an
`AddCommGroup (ZMod 2)` structure that is not reducibly defeq to the ring one, which breaks
instance search for `Module (ZMod 2) (Fin 6 → ZMod 2)` in some lemmas; disable it locally. -/
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- Binary `5 × 6` matrices. -/
abbrev Mat56 := Matrix (Fin 5) (Fin 6) (ZMod 2)

/-- Binary `4 × 4` matrices. -/
abbrev Mat4 := Matrix (Fin 4) (Fin 4) (ZMod 2)

/-- A binary linear code supported on `E` with minimum rank distance at least `3`. -/
structure IsCode (C : Submodule (ZMod 2) Mat56) : Prop where
  supp : ∀ M ∈ C, SupportedOn diagramE M
  rank : MinRankAtLeast C 3

/-- Rows `1, …, 4` and columns `0, …, 3`. -/
def bottom : Mat56 →ₗ[ZMod 2] Mat4 where
  toFun X := Matrix.of fun i j => X i.succ (Fin.castLE (by decide) j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The first four entries of row `0`. -/
def top : Mat56 →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun X := fun j => X 0 (Fin.castLE (by decide) j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem IsCode.mono {C C' : Submodule (ZMod 2) Mat56} (hC : IsCode C) (h : C' ≤ C) : IsCode C' :=
  ⟨fun M hM => hC.supp M (h hM), fun M hM h0 => hC.rank M (h hM) h0⟩

theorem bottom_apply (X : Mat56) (i j : Fin 4) :
    bottom X i j = X i.succ (Fin.castLE (by decide) j) := rfl

theorem top_apply (X : Mat56) (j : Fin 4) : top X j = X 0 (Fin.castLE (by decide) j) := rfl

theorem castLE_eq_castAdd (j : Fin 4) : (Fin.castLE (by decide) j : Fin 6) = Fin.castAdd 2 j :=
  Fin.ext rfl

theorem sum_fin6 {M : Type*} [AddCommMonoid M] (f : Fin 6 → M) :
    ∑ i, f i = ∑ i : Fin 4, f (Fin.castAdd 2 i) + ∑ i : Fin 2, f (Fin.natAdd 4 i) :=
  Fin.sum_univ_add (a := 4) (b := 2) f

theorem fin6_cases (j : Fin 6) :
    (∃ a : Fin 4, j = Fin.castAdd 2 a) ∨ ∃ k : Fin 2, j = Fin.natAdd 4 k := by
  revert j
  decide

theorem castAdd_ne_natAdd' (a : Fin 4) (b : Fin 2) :
    (Fin.castAdd 2 a : Fin 6) ≠ Fin.natAdd 4 b := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  omega

theorem natAdd_ne_castAdd' (a : Fin 4) (b : Fin 2) :
    (Fin.natAdd 4 b : Fin 6) ≠ Fin.castAdd 2 a :=
  (castAdd_ne_natAdd' a b).symm

theorem castAdd_ne_four (a : Fin 4) : (Fin.castAdd 2 a : Fin 6) ≠ 4 :=
  castAdd_ne_natAdd' a 0

theorem castAdd_ne_five (a : Fin 4) : (Fin.castAdd 2 a : Fin 6) ≠ 5 :=
  castAdd_ne_natAdd' a 1

theorem append_zero_four (n : Fin 4 → ZMod 2) : Fin.append n (0 : Fin 2 → ZMod 2) (4 : Fin 6) = 0 :=
  rfl

theorem append_zero_five (n : Fin 4 → ZMod 2) : Fin.append n (0 : Fin 2 → ZMod 2) (5 : Fin 6) = 0 :=
  rfl

theorem supp_succ_natAdd {X : Mat56} (hS : SupportedOn diagramE X) (i : Fin 4) (k : Fin 2) :
    X i.succ (Fin.natAdd 4 k) = 0 :=
  hS _ _ (by fin_cases k <;> simp [diagramE])

/-- Column vectors padded by two zeros are killed when the top row and bottom block kill them. -/
theorem mulVec_append_zero {X : Mat56} {n : Fin 4 → ZMod 2}
    (hb : bottom X *ᵥ n = 0) (ht : top X ⬝ᵥ n = 0) :
    X *ᵥ Fin.append n (0 : Fin 2 → ZMod 2) = 0 := by
  ext i
  rw [Matrix.mulVec, dotProduct, sum_fin6]
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero]
  induction i using Fin.cases with
  | zero => simpa [top_apply, dotProduct, castLE_eq_castAdd] using ht
  | succ i =>
    have := congrFun hb i
    simpa [bottom_apply, Matrix.mulVec, dotProduct, castLE_eq_castAdd] using this

theorem mulVec_single_natAdd {X : Mat56} (hS : SupportedOn diagramE X) (k : Fin 2)
    (h0 : X 0 (Fin.natAdd 4 k) = 0) : X *ᵥ Pi.single (Fin.natAdd 4 k) 1 = 0 := by
  rw [Matrix.mulVec_single_one]
  ext i
  induction i using Fin.cases with
  | zero => simpa using h0
  | succ i => simpa using supp_succ_natAdd hS i k

theorem pair_zero_of_comb {n1 n2 : Fin 4 → ZMod 2} (h1 : n1 ≠ 0) (h2 : n2 ≠ 0) (h12 : n1 ≠ n2)
    (a b : ZMod 2) (h : ∀ j, a * n1 j + b * n2 j = 0) : a = 0 ∧ b = 0 := by
  have hz : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact absurd (funext fun j => by simpa using h j) h2
  · exact absurd (funext fun j => by simpa using h j) h1
  · refine absurd (funext fun j => ?_) h12
    have hj := h j
    simp only [one_mul] at hj
    revert hj
    generalize n1 j = p
    generalize n2 j = q
    revert p q
    decide

/-- A codeword with zero tail whose top row and bottom block both kill two distinct nonzero
vectors has rank at most `2`, so it is zero. -/
theorem IsCode.eq_zero_of_kills {C : Submodule (ZMod 2) Mat56} (hC : IsCode C) {X : Mat56}
    (hX : X ∈ C) {n1 n2 : Fin 4 → ZMod 2} (h1 : n1 ≠ 0) (h2 : n2 ≠ 0) (h12 : n1 ≠ n2)
    (hb1 : bottom X *ᵥ n1 = 0) (hb2 : bottom X *ᵥ n2 = 0)
    (ht1 : top X ⬝ᵥ n1 = 0) (ht2 : top X ⬝ᵥ n2 = 0) (h4 : X 0 4 = 0) (h5 : X 0 5 = 0) :
    X = 0 := by
  by_contra hne
  have h3 := hC.rank X hX hne
  have hS := hC.supp X hX
  let v : Fin 4 → (Fin 6 → ZMod 2) :=
    ![(Fin.append n1 (0 : Fin 2 → ZMod 2) : Fin 6 → ZMod 2),
      (Fin.append n2 (0 : Fin 2 → ZMod 2) : Fin 6 → ZMod 2), Pi.single (Fin.natAdd 4 (0 : Fin 2) : Fin 6) 1,
      Pi.single (Fin.natAdd 4 (1 : Fin 2) : Fin 6) 1]
  have hli : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_four, v] at hg
    have e4 := congrFun hg (Fin.natAdd 4 (0 : Fin 2) : Fin 6)
    have e5 := congrFun hg (Fin.natAdd 4 (1 : Fin 2) : Fin 6)
    have hj : ∀ j : Fin 4, g 0 * n1 j + g 1 * n2 j = 0 := fun j => by
      have := congrFun hg (Fin.castAdd 2 j)
      simpa [Pi.single_apply, castAdd_ne_four, castAdd_ne_five] using this
    simp [append_zero_four, append_zero_five] at e4 e5
    obtain ⟨ha, hb⟩ := pair_zero_of_comb h1 h2 h12 _ _ hj
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · simpa using e4
    · simpa using e5
  have hker : Submodule.span (ZMod 2) (Set.range v) ≤ LinearMap.ker X.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    fin_cases k
    · exact mulVec_append_zero hb1 ht1
    · exact mulVec_append_zero hb2 ht2
    · exact mulVec_single_natAdd hS 0 h4
    · exact mulVec_single_natAdd hS 1 h5
  have hk : 4 ≤ Module.finrank (ZMod 2) (LinearMap.ker X.mulVecLin) := by
    have := Submodule.finrank_mono hker
    rw [finrank_span_eq_card hli] at this
    simpa using this
  have hrn := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  have hr : X.rank = Module.finrank (ZMod 2) (LinearMap.range X.mulVecLin) := rfl
  simp only [Module.finrank_fin_fun] at hrn
  omega

/-- A codeword whose bottom block has rank at most `1` has rank at most `2`, so it is zero. -/
theorem IsCode.eq_zero_of_bottom_eq_vecMulVec {C : Submodule (ZMod 2) Mat56} (hC : IsCode C)
    {X : Mat56} (hX : X ∈ C) (x y : Fin 4 → ZMod 2) (h : bottom X = vecMulVec x y) : X = 0 := by
  by_contra hne
  have h3 := hC.rank X hX hne
  have hS := hC.supp X hX
  let M : Matrix (Fin 5) (Fin 2) (ZMod 2) :=
    of fun i k => if k = 0 then (if i = 0 then 1 else 0) else Fin.cases 0 x i
  let N : Matrix (Fin 2) (Fin 6) (ZMod 2) :=
    of fun k j => if k = 0 then X 0 j else Fin.append y (0 : Fin 2 → ZMod 2) j
  have hMN : X = M * N := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    induction i using Fin.cases with
    | zero => simp [M, N]
    | succ i =>
      rcases fin6_cases j with ⟨j, rfl⟩ | ⟨k, rfl⟩
      · have := congrFun (congrFun h i) j
        rw [bottom_apply, castLE_eq_castAdd] at this
        simpa [M, N, vecMulVec] using this
      · simpa [M, N] using supp_succ_natAdd hS i k
  have : X.rank ≤ 2 := hMN ▸ (rank_mul_le_left M N).trans (rank_le_width M)
  omega

/-- The bottom block determines the codeword. -/
theorem IsCode.eq_of_bottom_eq {C : Submodule (ZMod 2) Mat56} (hC : IsCode C) {X Y : Mat56}
    (hX : X ∈ C) (hY : Y ∈ C) (h : bottom X = bottom Y) : X = Y := by
  have hsub : X - Y ∈ C := C.sub_mem hX hY
  have := hC.eq_zero_of_bottom_eq_vecMulVec hsub 0 0 (by
    have h0 : bottom (X - Y) = 0 := by rw [map_sub, h]; exact sub_self _
    rw [h0]
    ext
    simp [vecMulVec])
  exact sub_eq_zero.mp this

theorem IsCode.finrank_map_bottom {C : Submodule (ZMod 2) Mat56} (hC : IsCode C) :
    Module.finrank (ZMod 2) (C.map bottom) = Module.finrank (ZMod 2) C := by
  rw [← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro a b hab
  exact Subtype.ext (hC.eq_of_bottom_eq a.2 b.2 hab)

/-- The block-diagonal matrix `diag(1, A)`. -/
def lrL (A : Mat4) : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of fun i k => Fin.cases (Fin.cases 1 (fun _ => 0) k)
    (fun i' => Fin.cases 0 (fun k' => A i' k') k) i

/-- The block-diagonal matrix `diag(B, 1₂)`. -/
def lrR (B : Mat4) : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of fun l j => Fin.addCases (m := 4) (n := 2)
    (fun l' => Fin.addCases (m := 4) (n := 2) (fun j' => B l' j') (fun _ => 0) j)
    (fun l' => Fin.addCases (m := 4) (n := 2) (fun _ => 0) (fun j' => if l' = j' then 1 else 0) j) l

/-- The equivalence `X ↦ diag(1, A) * X * diag(B, 1₂)` of `5 × 6` matrices. -/
def lr (A B : Mat4) : Mat56 →ₗ[ZMod 2] Mat56 where
  toFun X := lrL A * X * lrR B
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

theorem lr_apply (A B : Mat4) (X : Mat56) : lr A B X = lrL A * X * lrR B := rfl


theorem lrL_mul_succ {n : ℕ} (A : Mat4) (Y : Matrix (Fin 5) (Fin n) (ZMod 2)) (i : Fin 4)
    (k : Fin n) :
    (lrL A * Y) i.succ k = ∑ m : Fin 4, A i m * Y m.succ k := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [lrL]

theorem lrL_mul_zero {n : ℕ} (A : Mat4) (Y : Matrix (Fin 5) (Fin n) (ZMod 2)) (k : Fin n) :
    (lrL A * Y) 0 k = Y 0 k := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [lrL]


theorem mul_lrR_castLE {n : ℕ} (B : Mat4) (Z : Matrix (Fin n) (Fin 6) (ZMod 2)) (r : Fin n)
    (j : Fin 4) :
    (Z * lrR B) r (Fin.castLE (by decide) j) =
      ∑ m : Fin 4, Z r (Fin.castLE (by decide) m) * B m j := by
  rw [Matrix.mul_apply, castLE_eq_castAdd, sum_fin6]
  simp [lrR, castLE_eq_castAdd]

theorem bottom_lr (A B : Mat4) (X : Mat56) : bottom (lr A B X) = A * bottom X * B := by
  ext i j
  rw [bottom_apply, lr_apply, mul_lrR_castLE, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [lrL_mul_succ, Matrix.mul_apply]
  simp [bottom_apply]

theorem lr_apply_zero_four (A B : Mat4) (X : Mat56) : lr A B X 0 4 = X 0 4 := by
  simp [lr, lrL, lrR, Matrix.mul_apply, Fin.sum_univ_succ, Fin.addCases]

theorem lr_apply_zero_five (A B : Mat4) (X : Mat56) : lr A B X 0 5 = X 0 5 := by
  simp [lr, lrL, lrR, Matrix.mul_apply, Fin.sum_univ_succ, Fin.addCases]

theorem lrL_mul (A A' : Mat4) : lrL A * lrL A' = lrL (A * A') := by
  ext i k
  induction i using Fin.cases with
  | zero => rw [lrL_mul_zero]; induction k using Fin.cases <;> simp [lrL, Matrix.mul_apply]
  | succ i =>
    rw [lrL_mul_succ]
    induction k using Fin.cases with
    | zero => simp [lrL]
    | succ k => simp [lrL, Matrix.mul_apply]

theorem lrL_one : lrL 1 = 1 := by
  ext i k
  induction i using Fin.cases <;> induction k using Fin.cases <;>
    simp [lrL, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem lrR_mul (B B' : Mat4) : lrR B * lrR B' = lrR (B * B') := by
  ext l j
  rw [Matrix.mul_apply, sum_fin6]
  rcases fin6_cases l with ⟨l, rfl⟩ | ⟨l, rfl⟩ <;> rcases fin6_cases j with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [lrR, Matrix.mul_apply]

theorem lrR_one : lrR 1 = 1 := by
  ext l j
  rcases fin6_cases l with ⟨l, rfl⟩ | ⟨l, rfl⟩ <;> rcases fin6_cases j with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [lrR, Matrix.one_apply, castAdd_ne_natAdd', natAdd_ne_castAdd'] <;>
    simp [Fin.ext_iff]

theorem lr_lr (A B A' B' : Mat4) (X : Mat56) :
    lr A' B' (lr A B X) = lr (A' * A) (B * B') X := by
  simp only [lr_apply, ← lrL_mul, ← lrR_mul, Matrix.mul_assoc]

theorem lr_one (X : Mat56) : lr 1 1 X = X := by
  simp [lr_apply, lrL_one, lrR_one]

theorem lr_injective {A B : Mat4} (hA : IsUnit A) (hB : IsUnit B) :
    Function.Injective (lr A B) := by
  obtain ⟨u, rfl⟩ := hA
  obtain ⟨v, rfl⟩ := hB
  intro X Y h
  have := congrArg (lr ↑u⁻¹ ↑v⁻¹) h
  rwa [lr_lr, lr_lr, Units.inv_mul, Units.mul_inv, lr_one, lr_one] at this

theorem isUnit_lrL {A : Mat4} (hA : IsUnit A) : IsUnit (lrL A) := by
  obtain ⟨u, rfl⟩ := hA
  exact ⟨⟨lrL u, lrL ↑u⁻¹, by rw [lrL_mul, Units.mul_inv, lrL_one],
    by rw [lrL_mul, Units.inv_mul, lrL_one]⟩, rfl⟩

theorem isUnit_lrR {B : Mat4} (hB : IsUnit B) : IsUnit (lrR B) := by
  obtain ⟨u, rfl⟩ := hB
  exact ⟨⟨lrR u, lrR ↑u⁻¹, by rw [lrR_mul, Units.mul_inv, lrR_one],
    by rw [lrR_mul, Units.inv_mul, lrR_one]⟩, rfl⟩

theorem mul_lrR_natAdd {n : ℕ} (B : Mat4) (Z : Matrix (Fin n) (Fin 6) (ZMod 2)) (r : Fin n)
    (k : Fin 2) :
    (Z * lrR B) r (Fin.natAdd 4 k) = Z r (Fin.natAdd 4 k) := by
  rw [Matrix.mul_apply, sum_fin6]
  simp [lrR]

theorem lr_succ_natAdd (A B : Mat4) {X : Mat56} (hS : SupportedOn diagramE X) (i : Fin 4)
    (k : Fin 2) : lr A B X i.succ (Fin.natAdd 4 k) = 0 := by
  rw [lr_apply, mul_lrR_natAdd, lrL_mul_succ]
  simp [supp_succ_natAdd hS]

/-- An equivalence with invertible blocks maps codes to codes. -/
theorem IsCode.map_lr {C : Submodule (ZMod 2) Mat56} (hC : IsCode C) {A B : Mat4}
    (hA : IsUnit A) (hB : IsUnit B) : IsCode (C.map (lr A B)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩ i j hij
    have hS := hC.supp X hX
    rcases fin6_cases j with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · exfalso
      have hj : diagramE (Fin.castAdd 2 j) = 5 := by fin_cases j <;> rfl
      have := i.isLt
      omega
    · induction i using Fin.cases with
      | zero =>
        have hk : diagramE (Fin.natAdd 4 k) = 1 := by fin_cases k <;> rfl
        simp [hk] at hij
      | succ i => exact lr_succ_natAdd A B hS i k
  · rintro _ ⟨X, hX, rfl⟩ hne
    have hX0 : X ≠ 0 := by
      rintro rfl
      exact hne (map_zero _)
    have hdL := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lrL hA)
    have hdR := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lrR hB)
    rw [lr_apply, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdR,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdL]
    exact hC.rank X hX hX0

theorem finrank_map_lr (C : Submodule (ZMod 2) Mat56) {A B : Mat4} (hA : IsUnit A)
    (hB : IsUnit B) : Module.finrank (ZMod 2) (C.map (lr A B)) = Module.finrank (ZMod 2) C := by
  exact (Submodule.equivMapOfInjective _ (lr_injective hA hB) C).finrank_eq.symm

/-- A subspace of dimension at least `12` contains one of dimension exactly `12`. -/
theorem exists_le_finrank_eq_twelve {C : Submodule (ZMod 2) Mat56}
    (h : 12 ≤ Module.finrank (ZMod 2) C) :
    ∃ C' : Submodule (ZMod 2) Mat56, C' ≤ C ∧ Module.finrank (ZMod 2) C' = 12 := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank h
  refine ⟨Submodule.span (ZMod 2) (Set.range (C.subtype ∘ f)), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact (f k).2
  · have hli : LinearIndependent (ZMod 2) (C.subtype ∘ f) := hf.map' C.subtype C.ker_subtype
    rw [finrank_span_eq_card hli, Fintype.card_fin]

end CounterexampleEtzion
