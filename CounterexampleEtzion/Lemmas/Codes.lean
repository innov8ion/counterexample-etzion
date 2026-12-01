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

/-- A codeword with zero tail whose top row and bottom block both kill two distinct nonzero
vectors has rank at most `2`, so it is zero. -/
theorem IsCode.eq_zero_of_kills {C : Submodule (ZMod 2) Mat56} (hC : IsCode C) {X : Mat56}
    (hX : X ∈ C) {n1 n2 : Fin 4 → ZMod 2} (h1 : n1 ≠ 0) (h2 : n2 ≠ 0) (h12 : n1 ≠ n2)
    (hb1 : bottom X *ᵥ n1 = 0) (hb2 : bottom X *ᵥ n2 = 0)
    (ht1 : top X ⬝ᵥ n1 = 0) (ht2 : top X ⬝ᵥ n2 = 0) (h4 : X 0 4 = 0) (h5 : X 0 5 = 0) :
    X = 0 := by
  sorry

/-- A codeword whose bottom block has rank at most `1` has rank at most `2`, so it is zero. -/
theorem IsCode.eq_zero_of_bottom_eq_vecMulVec {C : Submodule (ZMod 2) Mat56} (hC : IsCode C)
    {X : Mat56} (hX : X ∈ C) (x y : Fin 4 → ZMod 2) (h : bottom X = vecMulVec x y) : X = 0 := by
  sorry

/-- The bottom block determines the codeword. -/
theorem IsCode.eq_of_bottom_eq {C : Submodule (ZMod 2) Mat56} (hC : IsCode C) {X Y : Mat56}
    (hX : X ∈ C) (hY : Y ∈ C) (h : bottom X = bottom Y) : X = Y := by
  sorry

theorem IsCode.finrank_map_bottom {C : Submodule (ZMod 2) Mat56} (hC : IsCode C) :
    Module.finrank (ZMod 2) (C.map bottom) = Module.finrank (ZMod 2) C := by
  sorry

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

theorem bottom_lr (A B : Mat4) (X : Mat56) : bottom (lr A B X) = A * bottom X * B := by
  sorry

theorem lr_apply_zero_four (A B : Mat4) (X : Mat56) : lr A B X 0 4 = X 0 4 := by
  sorry

theorem lr_apply_zero_five (A B : Mat4) (X : Mat56) : lr A B X 0 5 = X 0 5 := by
  sorry

/-- An equivalence with invertible blocks maps codes to codes. -/
theorem IsCode.map_lr {C : Submodule (ZMod 2) Mat56} (hC : IsCode C) {A B : Mat4}
    (hA : IsUnit A) (hB : IsUnit B) : IsCode (C.map (lr A B)) := by
  sorry

theorem finrank_map_lr (C : Submodule (ZMod 2) Mat56) {A B : Mat4} (hA : IsUnit A)
    (hB : IsUnit B) : Module.finrank (ZMod 2) (C.map (lr A B)) = Module.finrank (ZMod 2) C := by
  sorry

/-- A subspace of dimension at least `12` contains one of dimension exactly `12`. -/
theorem exists_le_finrank_eq_twelve {C : Submodule (ZMod 2) Mat56}
    (h : 12 ≤ Module.finrank (ZMod 2) C) :
    ∃ C' : Submodule (ZMod 2) Mat56, C' ≤ C ∧ Module.finrank (ZMod 2) C' = 12 := by
  sorry

end CounterexampleEtzion
