module

public import CounterexampleEtzion.Lemmas.SatSound
public import CounterexampleEtzion.Lemmas.CheckersSpec
public import CounterexampleEtzion.Lemmas.Codes

@[expose] public section

/-!
# The kernel-lift obstruction

If `satOk Kb wit fuel cert` holds, no code contains, for every matrix of `Kb`, a codeword with
that bottom block and zero tail (arXiv:2608.08478v2, Lemma 1 and Proposition 6: the top rows of
such codewords would satisfy every clause).
-/

namespace CounterexampleEtzion

/-- The value of `form e n` under the assignment given by the top rows `x b` of codewords. -/
theorem ev_form (x : ℕ → Fin 4 → ZMod 2) (e n : ℕ) :
    ev (fun i => x (i / 4) ⟨i % 4, Nat.mod_lt _ (by decide)⟩) (form e n) =
      ∑ b ∈ Finset.range 10, bitF e b * (x b ⬝ᵥ toVec 4 n) := by
  sorry

theorem sat_core {Kb : List ℕ} {wit : List (ℕ × ℕ × ℕ)} {fuel cert : ℕ}
    (h : satOk Kb wit fuel cert = true) {C : Submodule (ZMod 2) Mat56} (hC : IsCode C)
    (hK : ∀ k ∈ Kb, ∃ X ∈ C, bottom X = toMat 4 4 k ∧ X 0 4 = 0 ∧ X 0 5 = 0) : False := by
  sorry

/-- The same obstruction after a left-right equivalence. -/
theorem sat_core_lr {Kb : List ℕ} {wit : List (ℕ × ℕ × ℕ)} {fuel cert : ℕ}
    (h : satOk Kb wit fuel cert = true) {A B : ℕ} (hA : isInv A = true) (hB : isInv B = true)
    {C : Submodule (ZMod 2) Mat56} (hC : IsCode C)
    (hK : ∀ k ∈ Kb, ∃ X ∈ C, bottom X = toMat 4 4 (mm (mm A k) B) ∧ X 0 4 = 0 ∧ X 0 5 = 0) :
    False := by
  sorry

end CounterexampleEtzion
