module

public import CounterexampleEtzion.Lemmas.Codes

@[expose] public section

/-!
# The dual spread set of a twelve-dimensional code

For a code `C` of dimension `12`, the matrices Frobenius-orthogonal to all bottom blocks form a
space of dimension at least `4` whose nonzero members are invertible
(arXiv:2608.08478v2, Lemma 3).
-/

namespace CounterexampleEtzion

open Matrix

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- The Frobenius (trace) form `∑ i j, A i j * M i j`. -/
def frob (A M : Mat4) : ZMod 2 := Matrix.trace (A * Mᵀ)

theorem frob_add_left (A B M : Mat4) : frob (A + B) M = frob A M + frob B M := by
  simp [frob, Matrix.add_mul, Matrix.trace_add]

theorem frob_smul_left (c : ZMod 2) (A M : Mat4) : frob (c • A) M = c * frob A M := by
  simp [frob, Matrix.trace_smul]

theorem frob_zero_left (M : Mat4) : frob 0 M = 0 := by
  simp [frob]

/-- The matrices orthogonal to every bottom block of `C`. -/
def dualSpace (C : Submodule (ZMod 2) Mat56) : Submodule (ZMod 2) Mat4 where
  carrier := {A | ∀ X ∈ C, frob A (bottom X) = 0}
  add_mem' := by
    intro a b ha hb X hX
    rw [frob_add_left, ha X hX, hb X hX, add_zero]
  zero_mem' := fun X _ => frob_zero_left _
  smul_mem' := by
    intro c a ha X hX
    rw [frob_smul_left, ha X hX, mul_zero]

theorem mem_dualSpace {C : Submodule (ZMod 2) Mat56} {A : Mat4} :
    A ∈ dualSpace C ↔ ∀ X ∈ C, frob A (bottom X) = 0 := Iff.rfl

theorem frob_add_right (A M N : Mat4) : frob A (M + N) = frob A M + frob A N := by
  simp [frob, Matrix.mul_add, Matrix.trace_add]

theorem frob_smul_right (c : ZMod 2) (A M : Mat4) : frob A (c • M) = c * frob A M := by
  simp [frob, Matrix.trace_smul]

/-- The Frobenius form as a bilinear map. -/
def frobL : Mat4 →ₗ[ZMod 2] Mat4 →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2) frob frob_add_left frob_smul_left frob_add_right frob_smul_right

theorem frobL_apply (A M : Mat4) : frobL A M = frob A M := rfl

theorem frob_vecMulVec (A : Mat4) (x y : Fin 4 → ZMod 2) :
    frob A (vecMulVec x y) = (x ᵥ* A) ⬝ᵥ y := by
  simp only [frob, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    vecMulVec_apply, vecMul, dotProduct, Fin.sum_univ_four]
  ring

theorem frob_single (A : Mat4) (i j : Fin 4) : frob A (Matrix.single i j 1) = A i j := by
  simp [frob, Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and]

theorem finrank_mat4 : Module.finrank (ZMod 2) Mat4 = 16 := by
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]

/-- The rank-one matrices with a fixed nonzero left factor. -/
def vecMulVecL (x : Fin 4 → ZMod 2) : (Fin 4 → ZMod 2) →ₗ[ZMod 2] Mat4 where
  toFun y := vecMulVec x y
  map_add' y z := by ext i j; simp [vecMulVec_apply, mul_add]
  map_smul' c y := by ext i j; simp [vecMulVec_apply]; ring

theorem vecMulVecL_injective {x : Fin 4 → ZMod 2} (hx : x ≠ 0) :
    Function.Injective (vecMulVecL x) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    exact hx (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
  intro y z h
  funext j
  have := congrFun (congrFun h i) j
  simp only [vecMulVecL, LinearMap.coe_mk, AddHom.coe_mk, vecMulVec_apply] at this
  exact mul_left_cancel₀ hi this

theorem finrank_dualSpace {C : Submodule (ZMod 2) Mat56} (hC : IsCode C)
    (hdim : Module.finrank (ZMod 2) C = 12) : 4 ≤ Module.finrank (ZMod 2) (dualSpace C) := by
  set U := C.map bottom with hU
  have hUdim : Module.finrank (ZMod 2) U = 12 := by rw [hU, hC.finrank_map_bottom, hdim]
  let Φ : Mat4 →ₗ[ZMod 2] U →ₗ[ZMod 2] ZMod 2 := frobL.compl₂ U.subtype
  have hker : LinearMap.ker Φ = dualSpace C := by
    ext A
    simp only [LinearMap.mem_ker, mem_dualSpace]
    constructor
    · intro h X hX
      have := LinearMap.congr_fun h ⟨bottom X, Submodule.mem_map_of_mem hX⟩
      simpa [Φ, frobL_apply] using this
    · intro h
      ext ⟨M, hM⟩
      obtain ⟨X, hX, rfl⟩ := hM
      simpa [Φ, frobL_apply] using h X hX
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hr : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ 12 := by
    have := Submodule.finrank_le (LinearMap.range Φ)
    rw [Module.finrank_linearMap, hUdim, Module.finrank_self] at this
    omega
  rw [hker] at hrn
  have h16 := finrank_mat4
  omega

theorem isUnit_of_mem_dualSpace {C : Submodule (ZMod 2) Mat56} (hC : IsCode C)
    (hdim : Module.finrank (ZMod 2) C = 12) {A : Mat4} (hA : A ∈ dualSpace C) (h0 : A ≠ 0) :
    IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx, hxA⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  set U := C.map bottom with hU
  have hUdim : Module.finrank (ZMod 2) U = 12 := by rw [hU, hC.finrank_map_bottom, hdim]
  set W := LinearMap.range (vecMulVecL x) with hW
  have hWdim : Module.finrank (ZMod 2) W = 4 := by
    rw [hW, LinearMap.finrank_range_of_inj (vecMulVecL_injective hx), Module.finrank_fin_fun]
  set H := LinearMap.ker (frobL A) with hH
  have hUH : U ≤ H := by
    rintro _ ⟨X, hX, rfl⟩
    exact hA X hX
  have hWH : W ≤ H := by
    rintro _ ⟨y, rfl⟩
    show frob A (vecMulVec x y) = 0
    rw [frob_vecMulVec, hxA, zero_dotProduct]
  have hHdim : Module.finrank (ZMod 2) H ≤ 15 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (frobL A)
    rw [finrank_mat4, ← hH] at hrn
    have hne : LinearMap.range (frobL A) ≠ ⊥ := by
      intro hb
      apply h0
      ext i j
      have : frobL A (Matrix.single i j 1) ∈ LinearMap.range (frobL A) :=
        LinearMap.mem_range_self _ _
      rw [hb, Submodule.mem_bot, frobL_apply, frob_single] at this
      simpa using this
    have : Module.finrank (ZMod 2) (LinearMap.range (frobL A)) ≠ 0 := by
      rwa [Ne, Submodule.finrank_eq_zero]
    omega
  have hsup : Module.finrank (ZMod 2) ↥(U ⊔ W) ≤ 15 :=
    (Submodule.finrank_mono (sup_le hUH hWH)).trans hHdim
  have hsi := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hinf : U ⊓ W ≠ ⊥ := by
    rw [Ne, ← Submodule.finrank_eq_zero]
    omega
  obtain ⟨M, hM, hM0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨⟨X, hX, hXM⟩, ⟨y, hy⟩⟩ := hM
  apply hM0
  have hX0 := hC.eq_zero_of_bottom_eq_vecMulVec hX x y (by rw [hXM]; exact hy.symm)
  rw [← hXM, hX0, map_zero]

end CounterexampleEtzion
