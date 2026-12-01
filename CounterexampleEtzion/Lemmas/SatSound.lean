module

public import CounterexampleEtzion.Lemmas.Bits

@[expose] public section

/-!
# Soundness of the refutation checker

`ev ρ f` is the value of the linear form with bitmask `f` under the assignment `ρ`. If
`refutes cl fuel cert` holds, no assignment satisfies every clause of `cl`.
-/

namespace CounterexampleEtzion

/-- The value of the linear form `f` (a bitmask over variables `0, …, 63`) under `ρ`. -/
def ev (ρ : ℕ → ZMod 2) (f : ℕ) : ZMod 2 := ∑ i ∈ Finset.range 64, bitF f i * ρ i

theorem ev_zero (ρ : ℕ → ZMod 2) : ev ρ 0 = 0 := by
  sorry

theorem ev_xor (ρ : ℕ → ZMod 2) (f g : ℕ) : ev ρ (f ^^^ g) = ev ρ f + ev ρ g := by
  sorry

/-- **Soundness of `refutes`.** Every assignment violates some clause: both of its forms have
value different from `1`. -/
theorem refutes_sound {cl : List (ℕ × ℕ)} {fuel cert : ℕ} (h : refutes cl fuel cert = true)
    (ρ : ℕ → ZMod 2) : ∃ c ∈ cl, ev ρ c.1 ≠ 1 ∧ ev ρ c.2 ≠ 1 := by
  sorry

end CounterexampleEtzion
