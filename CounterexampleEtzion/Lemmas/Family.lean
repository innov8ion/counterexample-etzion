module

public import CounterexampleEtzion.Lemmas.RowCone
public import CounterexampleEtzion.Lemmas.Base

@[expose] public section

/-!
# The family `𝓔_t` (arXiv:2608.08478v2, Corollary 10)

`𝓔_(t+1)` is the row cone of `𝓔_t` with `b = 12`, up to the cast
`6 + 12 t + 12 = 6 + 12 (t + 1)`; induction from the base case `𝓔_0 = E`.
-/

namespace CounterexampleEtzion

theorem six_add_twelve_mul (t : ℕ) : 6 + 12 * t + 12 = 6 + 12 * (t + 1) := by ring

/-- `𝓔_(t+1)` is the row cone of `𝓔_t` with `b = 12`, column by column through the cast. -/
theorem rowCone_diagramFamily (t : ℕ) (j : Fin (6 + 12 * t + 12)) :
    rowCone (diagramFamily t) 12 j =
      diagramFamily (t + 1) (Fin.cast (six_add_twelve_mul t) j) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [rowCone, Fin.append_left, diagramFamily, Fin.val_cast, Fin.val_castAdd]
    have hi := i.isLt
    split_ifs <;> omega
  · simp only [rowCone, Fin.append_right, diagramFamily, Fin.val_cast, Fin.val_natAdd]
    have hi := i.isLt
    split_ifs <;> omega

theorem rowCone_diagramFamily_eq (t : ℕ) :
    (fun j => diagramFamily (t + 1) (Fin.cast (six_add_twelve_mul t) j)) =
      rowCone (diagramFamily t) 12 :=
  funext fun j => (rowCone_diagramFamily t j).symm

theorem esBound_comp_cast {n n' : ℕ} (h : n = n') (c : Fin n' → ℕ) (d : ℕ) :
    esBound (fun j : Fin n => c (Fin.cast h j)) d = esBound c d := by
  subst h; rfl

theorem codeDimensions_comp_cast (F : Type*) [Field F] (m : ℕ) {n n' : ℕ} (h : n = n')
    (c : Fin n' → ℕ) (d : ℕ) :
    codeDimensions F m (fun j : Fin n => c (Fin.cast h j)) d = codeDimensions F m c d := by
  subst h; rfl

theorem esBound_diagramE' : esBound diagramE 3 = 12 := by
  apply le_antisymm
  · exact (ciInf_le (OrderBot.bddBelow _) 0).trans (by decide)
  · exact le_ciInf (by decide)

theorem diagramFamily_zero : diagramFamily 0 = diagramE := by
  funext j; fin_cases j <;> rfl

theorem isFerrersDiagram_diagramFamily (t : ℕ) :
    IsFerrersDiagram (t + 5) (diagramFamily t) := by
  refine ⟨fun a b hab => ?_, fun j => ?_, ⟨⟨0, by omega⟩, by simp [diagramFamily]⟩⟩
  · have hab' : (a : ℕ) ≤ b := hab
    have hb := b.isLt
    simp only [diagramFamily]
    split_ifs <;> omega
  · have hj := j.isLt
    simp only [diagramFamily]
    split_ifs <;> omega

theorem esBound_diagramFamily (t : ℕ) : esBound (diagramFamily t) (t + 3) = 12 := by
  induction t with
  | zero => rw [diagramFamily_zero]; exact esBound_diagramE'
  | succ t ih =>
    rw [← esBound_comp_cast (six_add_twelve_mul t), rowCone_diagramFamily_eq]
    exact esBound_rowCone_eq (diagramFamily t) (t + 3) 12 (by omega) ih.symm (by norm_num)

theorem isGreatest_codeDimensions_diagramFamily (t : ℕ) :
    IsGreatest (codeDimensions (ZMod 2) (t + 5) (diagramFamily t) (t + 3)) 11 := by
  induction t with
  | zero => rw [diagramFamily_zero]; exact isGreatest_codeDimensions_diagramE
  | succ t ih =>
    rw [← codeDimensions_comp_cast (ZMod 2) _ (six_add_twelve_mul t), rowCone_diagramFamily_eq]
    rw [codeDimensions_rowCone (ZMod 2) (t + 5) (diagramFamily t) (t + 3) 12 (by omega)
      (esBound_diagramFamily t).symm (by norm_num)]
    exact ih

end CounterexampleEtzion
