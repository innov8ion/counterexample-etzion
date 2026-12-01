module

public import CounterexampleEtzion.Lemmas.Dual
public import CounterexampleEtzion.Lemmas.ClassSound
public import CounterexampleEtzion.Lemmas.Cert.Filter

@[expose] public section

/-!
# Normal form of a twelve-dimensional code

A code of dimension `12` is equivalent to one whose bottom blocks include the twelve matrices
`Cert.ub k` of one of the three classes (arXiv:2608.08478v2, Lemma 1, Lemma 3 and the invariance
under left-right equivalence).
-/

namespace CounterexampleEtzion

open Matrix

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem frob_toMat (a b : ℕ) : frob (toMat 4 4 a) (toMat 4 4 b) = ((dot a b : ℕ) : ZMod 2) :=
  (dot_cast a b).symm

theorem frob_comm (A M : Mat4) : frob A M = frob M A := by
  unfold frob
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Invariance of the Frobenius form under a pair of mutually inverse transformations. -/
theorem frob_lr (P Q P' Q' X M : Mat4) (hP : P' * P = 1) (hQ : Q * Q' = 1) :
    frob (P * X * Q) (P'ᵀ * M * Q'ᵀ) = frob X M := by
  unfold frob
  have h1 : P * X * Q * (P'ᵀ * M * Q'ᵀ)ᵀ = P * (X * Mᵀ * P') := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose]
    calc P * X * Q * (Q' * (Mᵀ * P')) = P * X * (Q * Q') * (Mᵀ * P') := by
          simp only [Matrix.mul_assoc]
      _ = P * (X * Mᵀ * P') := by rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, Matrix.mul_assoc, hP, Matrix.mul_one]

/-- The space orthogonal to four matrices admitting a dual family has dimension `12`. -/
theorem finrank_ker_pi_frob (S D : Fin 4 → Mat4)
    (h : ∀ i j, frob (S i) (D j) = if i = j then 1 else 0) :
    Module.finrank (ZMod 2) (LinearMap.ker (LinearMap.pi fun i => frobL (S i))) = 12 := by
  set Φ : Mat4 →ₗ[ZMod 2] (Fin 4 → ZMod 2) := LinearMap.pi fun i => frobL (S i) with hΦ
  have hsurj : Function.Surjective Φ := by
    intro v
    refine ⟨∑ j, v j • D j, ?_⟩
    funext i
    rw [hΦ, LinearMap.pi_apply, map_sum]
    simp [frobL_apply, h]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, finrank_mat4] at hrn
  omega

theorem exists_basis_dual {k : ℕ} (hk : k < 3) :
    ∃ s d : Fin 4 → ℕ, (∀ i, s i ∈ spreadBasis k) ∧
      ∀ i j, dot (d j) (s i) = if i = j then 1 else 0 := by
  interval_cases k
  · exact ⟨![33439, 16862, 10743, 7658], ![11, 5, 10, 6], by decide, by decide +kernel⟩
  · exact ⟨![11175, 33825, 58261, 5883], ![10, 13, 14, 8], by decide, by decide +kernel⟩
  · exact ⟨![9790, 21431, 33825, 14402], ![8, 12, 13, 6], by decide, by decide +kernel⟩

theorem ub_dot {k : ℕ} (hk : k < 3) {u s : ℕ} (hu : u ∈ Cert.ub k) (hs : s ∈ spreadBasis k) :
    dot u s = 0 := by
  have hok : ubOk k (Cert.ub k) = true := by
    interval_cases k
    · exact Cert.ub0_ok
    · exact Cert.ub1_ok
    · exact Cert.ub2_ok
  rw [ubOk, List.all_eq_true] at hok
  have := hok u hu
  rw [List.all_eq_true] at this
  exact (eqN_iff _ _).mp (this s hs)

theorem normal_form {C : Submodule (ZMod 2) Mat56} (hC : IsCode C)
    (hdim : Module.finrank (ZMod 2) C = 12) :
    ∃ k, k < 3 ∧ ∃ C' : Submodule (ZMod 2) Mat56, IsCode C' ∧
      ∀ u ∈ Cert.ub k, ∃ X ∈ C', bottom X = toMat 4 4 u := by
  obtain ⟨P, Q, hP, hQ, k, hk, hS⟩ := spread_classification (dualSpace C)
    (finrank_dualSpace hC hdim) (fun A hA h0 => isUnit_of_mem_dualSpace hC hdim hA h0)
  obtain ⟨p, rfl⟩ := hP
  obtain ⟨q, rfl⟩ := hQ
  have hA : IsUnit ((↑p⁻¹ : Mat4)ᵀ) :=
    ⟨⟨(↑p⁻¹ : Mat4)ᵀ, (↑p : Mat4)ᵀ, by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩, rfl⟩
  have hB : IsUnit ((↑q⁻¹ : Mat4)ᵀ) :=
    ⟨⟨(↑q⁻¹ : Mat4)ᵀ, (↑q : Mat4)ᵀ, by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩, rfl⟩
  set A : Mat4 := (↑p⁻¹ : Mat4)ᵀ with hAdef
  set B : Mat4 := (↑q⁻¹ : Mat4)ᵀ with hBdef
  have hC' : IsCode (C.map (lr A B)) := hC.map_lr hA hB
  refine ⟨k, hk, C.map (lr A B), hC', ?_⟩
  have horth : ∀ s ∈ spreadBasis k, ∀ Y ∈ C,
      frob (toMat 4 4 s) (bottom (lr A B Y)) = 0 := by
    intro s hs Y hY
    obtain ⟨X, hX, hXs⟩ := hS s hs
    rw [← hXs, bottom_lr, hAdef, hBdef, frob_lr _ _ _ _ _ _ (Units.inv_mul p) (Units.mul_inv q)]
    exact hX Y hY
  obtain ⟨s, d, hs, hsd⟩ := exists_basis_dual hk
  set T := LinearMap.ker (LinearMap.pi fun i => frobL (toMat 4 4 (s i))) with hT
  have hTdim : Module.finrank (ZMod 2) T = 12 := by
    apply finrank_ker_pi_frob (fun i => toMat 4 4 (s i)) (fun j => toMat 4 4 (d j))
    intro i j
    rw [frob_comm, frob_toMat, hsd]
    split_ifs <;> simp
  have hmem : ∀ M : Mat4, M ∈ T ↔ ∀ i, frob (toMat 4 4 (s i)) M = 0 := by
    intro M
    rw [hT, LinearMap.mem_ker]
    constructor
    · intro h i
      exact congrFun h i
    · intro h
      funext i
      exact h i
  have hle : (C.map (lr A B)).map bottom ≤ T := by
    rintro _ ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
    exact (hmem _).mpr fun i => horth _ (hs i) Y hY
  have hUdim : Module.finrank (ZMod 2) ((C.map (lr A B)).map bottom) = 12 := by
    rw [hC'.finrank_map_bottom, finrank_map_lr C hA hB, hdim]
  have heq : (C.map (lr A B)).map bottom = T :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hUdim, hTdim])
  intro u hu
  have huT : toMat 4 4 u ∈ T := by
    rw [hmem]
    intro i
    rw [frob_comm, frob_toMat, ub_dot hk hu (hs i), Nat.cast_zero]
  rw [← heq] at huT
  obtain ⟨X, hX, hXu⟩ := huT
  exact ⟨X, hX, hXu⟩

end CounterexampleEtzion
