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
  simp [ev, bitF_zero]

theorem ev_xor (ρ : ℕ → ZMod 2) (f g : ℕ) : ev ρ (f ^^^ g) = ev ρ f + ev ρ g := by
  simp only [ev, bitF_xor, add_mul, Finset.sum_add_distrib]

/-! ### Soundness of the linear-algebra steps -/

/-- `ρ` satisfies every equation of the system `s`, whose right-hand sides are bits. -/
def SysSat (ρ : ℕ → ZMod 2) (s : Sys) : Prop := ∀ e ∈ s, e.2 ≤ 1 ∧ ev ρ e.1 = (e.2 : ZMod 2)

theorem two_eq_zero_zmod2 : (2 : ZMod 2) = 0 := by decide

theorem xor_le_one {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : a ^^^ b ≤ 1 := by
  interval_cases a <;> interval_cases b <;> decide

theorem cast_xor_of_le_one {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    ((a ^^^ b : ℕ) : ZMod 2) = a + b := by
  interval_cases a <;> interval_cases b <;> decide

theorem red_sound (ρ : ℕ → ZMod 2) :
    ∀ (s : Sys) (f r : ℕ), SysSat ρ s → r ≤ 1 →
      (red s f r).2 ≤ 1 ∧ ev ρ (red s f r).1 + ((red s f r).2 : ZMod 2) = ev ρ f + r
  | [], f, r, _, hr => by simp [red, hr]
  | (m, rr) :: s, f, r, hs, hr => by
    have hm := hs (m, rr) List.mem_cons_self
    have hs' : SysSat ρ s := fun e he => hs e (List.mem_cons_of_mem _ he)
    simp only at hm
    rw [red]
    cases Nat.blt (Nat.xor f m) f
    · exact red_sound ρ s f r hs' hr
    · obtain ⟨h1, h2⟩ := red_sound ρ s (Nat.xor f m) (Nat.xor r rr) hs'
        (xor_le_one hr hm.1)
      refine ⟨h1, ?_⟩
      simp only [Bool.cond_true]
      rw [h2, natXor_eq, natXor_eq, ev_xor, cast_xor_of_le_one hr hm.1]
      linear_combination hm.2 + (rr : ZMod 2) * two_eq_zero_zmod2

theorem mem_ins (e : ℕ × ℕ) (f r : ℕ) : ∀ s : Sys, e ∈ ins s f r → e = (f, r) ∨ e ∈ s
  | [], h => by simpa [ins] using h
  | (m, rr) :: s, h => by
    rw [ins] at h
    cases hb : Nat.blt f m <;> rw [hb] at h <;> simp only [Bool.cond_true, Bool.cond_false] at h
    · simp only [List.mem_cons] at h ⊢
      tauto
    · simp only [List.mem_cons] at h ⊢
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · rcases mem_ins e f r s h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inr h')

theorem add_sound {ρ : ℕ → ZMod 2} {s : Sys} {f r : ℕ} (hs : SysSat ρ s) (hr : r ≤ 1)
    (hf : ev ρ f = r) : ∃ s', add s f r = some s' ∧ SysSat ρ s' := by
  obtain ⟨h1, h2⟩ := red_sound ρ s f r hs hr
  have h3 : ev ρ (red s f r).1 = ((red s f r).2 : ZMod 2) := by
    linear_combination h2 + hf + ((r : ZMod 2) - ((red s f r).2 : ZMod 2)) * two_eq_zero_zmod2
  unfold add addAux
  generalize red s f r = p at h1 h3
  obtain ⟨p1, p2⟩ := p
  simp only at h1 h3 ⊢
  by_cases hp1 : p1 = 0
  · subst hp1
    rw [ev_zero] at h3
    have hp2 : p2 = 0 := by
      interval_cases p2
      · rfl
      · exact absurd h3 (by decide)
    subst hp2
    exact ⟨s, by simp [eqN], hs⟩
  · have hb : eqN p1 0 = false :=
      Bool.eq_false_iff.mpr (fun h => hp1 (Nat.eq_of_beq_eq_true h))
    refine ⟨ins s p1 p2, by simp [hb], ?_⟩
    intro e he
    rcases mem_ins e p1 p2 s he with h | h
    · subst h
      exact ⟨h1, h3⟩
    · exact hs e h

theorem det0_sound {ρ : ℕ → ZMod 2} {s : Sys} {f : ℕ} (hs : SysSat ρ s)
    (h : det0 s f = true) : ev ρ f = 0 := by
  obtain ⟨_, h2⟩ := red_sound ρ s f 0 hs (Nat.zero_le _)
  unfold det0 at h
  generalize red s f 0 = p at h h2
  obtain ⟨p1, p2⟩ := p
  simp only [eqN, Bool.and_eq_true, Nat.beq_eq] at h h2
  obtain ⟨rfl, rfl⟩ := h
  rw [ev_zero] at h2
  simpa using h2.symm

theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

/-- If `ρ` satisfies every clause and the system, no branch of the replay closes. -/
theorem node_none {cl : List (ℕ × ℕ)} {ρ : ℕ → ZMod 2}
    (hcl : ∀ c ∈ cl, ev ρ c.1 = 1 ∨ ev ρ c.2 = 1) :
    ∀ (fuel : ℕ) (s : Sys) (st : ℕ), SysSat ρ s → node cl fuel s st = none
  | 0, _, _, _ => by simp [node]
  | fuel + 1, s, st, hs => by
    rw [node]
    cases hb1 : Nat.blt (Nat.land st 255) 120 <;> simp only [Bool.cond_true, Bool.cond_false]
    · cases hb2 : eqN (Nat.land st 255) 120 <;> simp only [Bool.cond_true, Bool.cond_false]
      · cases hb3 : eqN (Nat.land st 255) 121 <;> simp only [Bool.cond_true, Bool.cond_false]
        split
        · rfl
        · rename_i c hc
          have hcm := List.mem_of_getElem? hc
          rcases zmod2_cases (ev ρ c.1) with h0 | h1
          · have h2 : ev ρ c.2 = 1 := (hcl c hcm).resolve_left (by rw [h0]; decide)
            split
            · rfl
            · rename_i st3 _
              obtain ⟨s0, hs0, hs0'⟩ := add_sound hs (Nat.zero_le _) (by rw [h0]; simp)
              obtain ⟨s1, hs1, hs1'⟩ := add_sound hs0' le_rfl (by rw [h2]; simp)
              rw [hs0, Option.bind_some, hs1]
              simp only [afterAdd]
              exact node_none hcl fuel s1 st3 hs1'
          · obtain ⟨s1, hs1, hs1'⟩ := add_sound hs le_rfl (by rw [h1]; simp)
            rw [hs1]
            simp only [afterAdd]
            rw [node_none hcl fuel s1 _ hs1']
      · split
        · rfl
        · rename_i c hc
          have hcm := List.mem_of_getElem? hc
          cases hd1 : det0 s c.1 <;> cases hd2 : det0 s c.2 <;>
            simp only [Bool.and_false, Bool.false_and, Bool.and_self, Bool.cond_false,
              Bool.cond_true]
          exfalso
          have e1 := det0_sound hs hd1
          have e2 := det0_sound hs hd2
          rcases hcl c hcm with h | h
          · rw [e1] at h; exact absurd h (by decide)
          · rw [e2] at h; exact absurd h (by decide)
    · split
      · rfl
      · rename_i c hc
        have hcm := List.mem_of_getElem? hc
        cases hd1 : det0 s c.1
        · cases hd2 : det0 s c.2
          · simp only [Bool.cond_false]
          · simp only [Bool.cond_false, Bool.cond_true]
            have e2 := det0_sound hs hd2
            have e1 : ev ρ c.1 = 1 := (hcl c hcm).resolve_right (by rw [e2]; decide)
            obtain ⟨s1, hs1, hs1'⟩ := add_sound hs le_rfl (by rw [e1]; simp)
            rw [hs1]
            simp only [afterAdd]
            exact node_none hcl fuel s1 _ hs1'
        · simp only [Bool.cond_true]
          have e1 := det0_sound hs hd1
          have e2 : ev ρ c.2 = 1 := (hcl c hcm).resolve_left (by rw [e1]; decide)
          obtain ⟨s1, hs1, hs1'⟩ := add_sound hs le_rfl (by rw [e2]; simp)
          rw [hs1]
          simp only [afterAdd]
          exact node_none hcl fuel s1 _ hs1'

/-- **Soundness of `refutes`.** Every assignment violates some clause: both of its forms have
value different from `1`. -/
theorem refutes_sound {cl : List (ℕ × ℕ)} {fuel cert : ℕ} (h : refutes cl fuel cert = true)
    (ρ : ℕ → ZMod 2) : ∃ c ∈ cl, ev ρ c.1 ≠ 1 ∧ ev ρ c.2 ≠ 1 := by
  by_contra hne
  push Not at hne
  have hcl : ∀ c ∈ cl, ev ρ c.1 = 1 ∨ ev ρ c.2 = 1 := by
    intro c hc
    by_cases h1 : ev ρ c.1 = 1
    · exact Or.inl h1
    · exact Or.inr (hne c hc h1)
  have hn := node_none hcl fuel [] cert (by simp [SysSat])
  simp [refutes, hn] at h

end CounterexampleEtzion
