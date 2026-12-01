module

public import CounterexampleEtzion.Lemmas.FilterSound
public import CounterexampleEtzion.Lemmas.SatCore
public import CounterexampleEtzion.Lemmas.Cert.Sat

@[expose] public section

/-!
# No code in normal form

No code contains codewords whose bottom blocks are the twelve matrices of a class
(arXiv:2608.08478v2, Lemma 5 and Proposition 6).

* Classes II and III: the tail functionals would be good with a good sum, but no two good
  functionals have a good sum (`Cert.noPair1`, `Cert.noPair2`).
* Field class: the pair of tail functionals is one of `validPairs Cert.good0`; its transport
  certificate carries a refuted kernel representative into the tail kernel.
-/

namespace CounterexampleEtzion

/-- Every kernel representative is refuted. -/
theorem satKb_refuted (r : ℕ) :
    ∃ wit fuel cert, satOk (Cert.satKb r) wit fuel cert = true := by
  match r with
  | 0 => exact ⟨_, _, _, Cert.sat0_ok⟩
  | 1 => exact ⟨_, _, _, Cert.sat1_ok⟩
  | 2 => exact ⟨_, _, _, Cert.sat2_ok⟩
  | _ + 3 => exact ⟨_, _, _, Cert.sat3_ok⟩

theorem core {k : ℕ} (hk : k < 3) {C : Submodule (ZMod 2) Mat56} (hC : IsCode C)
    (h : ∀ u ∈ Cert.ub k, ∃ X ∈ C, bottom X = toMat 4 4 u) : False := by
  obtain ⟨Xs, hXs⟩ :=
    exists_forall₂_of_forall_mem (P := fun (X : Mat56) u => X ∈ C ∧ bottom X = toMat 4 4 u) h
  interval_cases k
  · -- field class
    have hlen : Cert.ub0.length = 12 := by decide
    obtain ⟨h4, h5, h45⟩ :=
      tails_mem_good hlen (by decide) Cert.vt0_ok (by decide) Cert.good0_eq hC hXs
    have hmem := mem_validPairs h4 h5 h45
    rw [Cert.validPairs0_eq] at hmem
    have key : ∀ (ps : List (ℕ × ℕ)) (ts : List (ℕ × ℕ × ℕ × List ℕ)),
        allZip (trOk Cert.ub0 Cert.satKb) ps ts = true →
        (tailMask 4 Xs, tailMask 5 Xs) ∈ ps → False := by
      intro ps ts hz hin
      obtain ⟨t, -, ht⟩ := exists_of_allZip hz hin
      obtain ⟨hA, hB, hK⟩ := trOk_sound hlen hXs ht
      obtain ⟨wit, fuel, cert, hs⟩ := satKb_refuted t.1
      exact sat_core_lr hs hA hB hC hK
    simp only [List.mem_append] at hmem
    rcases hmem with ((((h | h) | h) | h) | h) | h
    · exact key _ _ Cert.trans0_ok h
    · exact key _ _ Cert.trans1_ok h
    · exact key _ _ Cert.trans2_ok h
    · exact key _ _ Cert.trans3_ok h
    · exact key _ _ Cert.trans4_ok h
    · exact key _ _ Cert.trans5_ok h
  · -- class II
    obtain ⟨h4, h5, h45⟩ :=
      tails_mem_good (Ub := Cert.ub1) (by decide) (by decide) Cert.vt1_ok (by decide) Cert.good1_eq hC hXs
    exact noPair_false Cert.noPair1 h4 h5 h45
  · -- class III
    obtain ⟨h4, h5, h45⟩ :=
      tails_mem_good (Ub := Cert.ub2) (by decide) (by decide) Cert.vt2_ok (by decide) Cert.good2_eq hC hXs
    exact noPair_false Cert.noPair2 h4 h5 h45

end CounterexampleEtzion
