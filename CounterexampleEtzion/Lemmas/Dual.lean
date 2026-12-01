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

theorem finrank_dualSpace {C : Submodule (ZMod 2) Mat56} (hC : IsCode C)
    (hdim : Module.finrank (ZMod 2) C = 12) : 4 ≤ Module.finrank (ZMod 2) (dualSpace C) := by
  sorry

theorem isUnit_of_mem_dualSpace {C : Submodule (ZMod 2) Mat56} (hC : IsCode C)
    (hdim : Module.finrank (ZMod 2) C = 12) {A : Mat4} (hA : A ∈ dualSpace C) (h0 : A ≠ 0) :
    IsUnit A := by
  sorry

end CounterexampleEtzion
