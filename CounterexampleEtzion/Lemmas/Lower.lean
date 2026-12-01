module

public import CounterexampleEtzion.Lemmas.CheckersSpec
public import CounterexampleEtzion.Lemmas.Codes
public import CounterexampleEtzion.Lemmas.Cert.Lower

@[expose] public section

/-!
# The dimension-11 code

The span of the eleven generators of arXiv:2608.08478v2, Section 6, is supported on `E`, has
dimension `11`, and each of its `2047` nonzero members has a nonzero `3 × 3` minor.
-/

namespace CounterexampleEtzion

private theorem natCast_zmod2_eq_bitF (n : ℕ) : (n : ZMod 2) = bitF n 0 := by
  rw [← bitAt_cast, bitAt_eq, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [(ZMod.natCast_eq_zero_iff_even).2 (Nat.even_iff.2 h)]; simp [h]
  · rw [ZMod.natCast_eq_one_iff_odd.2 (Nat.odd_iff.2 h)]; simp [h]

private theorem cast_land (a b : ℕ) : ((Nat.land a b : ℕ) : ZMod 2) = (a : ZMod 2) * b := by
  rw [natCast_zmod2_eq_bitF, natCast_zmod2_eq_bitF a, natCast_zmod2_eq_bitF b]
  unfold bitF
  rw [show Nat.land a b = a &&& b from rfl, Nat.testBit_and]
  cases a.testBit 0 <;> cases b.testBit 0 <;> simp

private theorem cast_xor (a b : ℕ) : ((Nat.xor a b : ℕ) : ZMod 2) = (a : ZMod 2) + b := by
  rw [natCast_zmod2_eq_bitF, natCast_zmod2_eq_bitF a, natCast_zmod2_eq_bitF b, natXor_eq, bitF_xor]

private theorem zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> decide

private theorem det3_zmod2 (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    A.det = A 0 0 * (A 1 1 * A 2 2) + A 0 0 * (A 1 2 * A 2 1) +
      (A 0 1 * (A 1 0 * A 2 2) + A 0 1 * (A 1 2 * A 2 0)) +
      (A 0 2 * (A 1 0 * A 2 1) + A 0 2 * (A 1 1 * A 2 0)) := by
  rw [Matrix.det_fin_three]
  simp only [zmod2_sub_eq_add]
  ring

/-- `minor3` certifies rank at least three. -/
theorem rank_ge_three_of_minor3 {x m : ℕ} (h : minor3 x m = true) : 3 ≤ (toMat 5 6 x).rank := by
  unfold minor3 at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hr1, hr2⟩, hr3⟩, hc1⟩, hc2⟩, hc3⟩, hd⟩ := h
  rw [eqN_iff] at hd
  have hd' := congrArg (fun n : ℕ => (n : ZMod 2)) hd
  simp only [cast_xor, cast_land, bit56, bitAt_cast, Nat.cast_one] at hd'
  let S := (toMat 5 6 x).submatrix ![(⟨_, hr1⟩ : Fin 5), ⟨_, hr2⟩, ⟨_, hr3⟩]
    ![(⟨_, hc1⟩ : Fin 6), ⟨_, hc2⟩, ⟨_, hc3⟩]
  have hdet : S.det = 1 := by
    rw [det3_zmod2, ← hd']
    rfl
  have hrank : S.rank = 3 := by
    rw [Matrix.rank_of_isUnit S ((Matrix.isUnit_iff_isUnit_det S).2 (by rw [hdet]; exact isUnit_one))]
    simp
  rw [← hrank]
  exact Matrix.rank_submatrix_le _ _ _

/- Make `AddCommGroup (ZMod 2)` resolve through the ring structure, so that the `Module (ZMod 2)`
instances of matrices are found for the `selSum` lemmas. -/
attribute [local instance high] Ring.toAddCommGroup

theorem exists_minor3_of_minorsOk {gens : List ℕ} :
    ∀ {start : ℕ} {ms : List ℕ}, minorsOk gens start ms = true →
      ∀ n, start ≤ n → n < start + ms.length → ∃ m, minor3 (xorSel gens n) m = true
  | _, [], _, n, h1, h2 => by simp at h2; omega
  | start, m :: ms, h, n, h1, h2 => by
    simp only [minorsOk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨m, h.1⟩
    · exact exists_minor3_of_minorsOk h.2 n hlt (by simp at h2; omega)

theorem gens_exists_minor3 (n : ℕ) (h1 : 1 ≤ n) (h2 : n < 2048) :
    ∃ m, minor3 (xorSel Cert.gens n) m = true := by
  obtain ⟨a0, l0⟩ := Cert.minors0_ok
  obtain ⟨a1, l1⟩ := Cert.minors1_ok
  obtain ⟨a2, l2⟩ := Cert.minors2_ok
  obtain ⟨a3, l3⟩ := Cert.minors3_ok
  by_cases b0 : n < 512
  · exact exists_minor3_of_minorsOk a0 n h1 (by omega)
  by_cases b1 : n < 1024
  · exact exists_minor3_of_minorsOk a1 n (by omega) (by omega)
  by_cases b2 : n < 1536
  · exact exists_minor3_of_minorsOk a2 n (by omega) (by omega)
  · exact exists_minor3_of_minorsOk a3 n (by omega) (by omega)

/-- The generators as matrices. -/
def gensMat : List Mat56 := Cert.gens.map (toMat 5 6)

theorem gensMat_length : gensMat.length = 11 := rfl

theorem rank_selSum_gensMat {c : ℕ} (h0 : c ≠ 0) (h : c < 2 ^ 11) :
    3 ≤ (selSum gensMat c).rank := by
  obtain ⟨m, hm⟩ := gens_exists_minor3 c (by omega) (by simpa using h)
  rw [gensMat, ← toMat_xorSel]
  exact rank_ge_three_of_minor3 hm

theorem selSum_gensMat_ne_zero {c : ℕ} (h0 : c ≠ 0) (h : c < 2 ^ 11) :
    selSum gensMat c ≠ 0 := by
  intro hz
  have := rank_selSum_gensMat h0 h
  rw [hz, Matrix.rank_zero] at this
  omega

theorem gens_supported : ∀ g ∈ Cert.gens, ∀ i : Fin 5, ∀ j : Fin 6,
    diagramE j ≤ (i : ℕ) → g.testBit (6 * i + j) = false := by
  decide

theorem supportedOn_gensMat : ∀ M ∈ gensMat, SupportedOn diagramE M := by
  intro M hM i j hij
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hM
  simp only [toMat, Matrix.of_apply]
  rw [bitF_eq_zero_iff]
  exact gens_supported g hg i j hij

theorem lower_bound_code :
    ∃ C : Submodule (ZMod 2) Mat56,
      (∀ M ∈ C, SupportedOn diagramE M) ∧ MinRankAtLeast C 3 ∧
        Module.finrank (ZMod 2) C = 11 := by
  refine ⟨Submodule.span (ZMod 2) {y | y ∈ gensMat}, ?_, ?_, ?_⟩
  · intro M hM
    induction hM using Submodule.span_induction with
    | mem y hy => exact supportedOn_gensMat y hy
    | zero => intro i j _; rfl
    | add y z _ _ hy hz =>
      intro i j hij
      rw [Matrix.add_apply, hy i j hij, hz i j hij, add_zero]
    | smul a y _ hy =>
      intro i j hij
      rw [Matrix.smul_apply, hy i j hij, smul_zero]
  · intro M hM hne
    obtain ⟨c, hc, rfl⟩ := exists_selSum_of_mem_span hM
    have h0 : c ≠ 0 := by
      rintro rfl
      exact hne (selSum_zero _)
    exact rank_selSum_gensMat h0 (by simpa [gensMat_length] using hc)
  · set C := Submodule.span (ZMod 2) {y | y ∈ gensMat} with hC
    let f : Fin (2 ^ 11) → C := fun c =>
      ⟨selSum gensMat c, selSum_mem (fun x hx => Submodule.subset_span hx) _⟩
    have hf : Function.Bijective f := by
      constructor
      · intro c d hcd
        have he : selSum gensMat (c : ℕ) = selSum gensMat d := congrArg Subtype.val hcd
        have hx : selSum gensMat ((c : ℕ) ^^^ d) = 0 := by
          rw [selSum_xor, he]
          rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]
        by_contra hne
        have hne' : (c : ℕ) ^^^ d ≠ 0 := by
          rw [Ne, Nat.xor_eq_zero_iff]
          exact fun h => hne (Fin.ext h)
        exact selSum_gensMat_ne_zero hne' (Nat.xor_lt_two_pow c.isLt d.isLt) hx
      · rintro ⟨M, hM⟩
        obtain ⟨c, hc, hMc⟩ := exists_selSum_of_mem_span hM
        exact ⟨⟨c, by simpa [gensMat_length] using hc⟩, Subtype.ext hMc.symm⟩
    have hcard := Nat.card_eq_of_bijective f hf
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C), Nat.card_zmod, Nat.card_fin] at hcard
    exact Nat.pow_right_injective le_rfl hcard.symm

end CounterexampleEtzion
