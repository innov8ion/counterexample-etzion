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

/- As in `Codes.lean`: this generic instance breaks instance search for the module structure on
matrices over `ZMod 2`; disable it locally. -/
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! ### Helper lemmas -/

theorem testBit_formAux (k : ℕ) : ∀ (e n i : ℕ), n < 16 →
    (formAux k e n).testBit i = (decide (i / 4 < k) && e.testBit (i / 4) && n.testBit (i % 4)) := by
  induction k with
  | zero => intro e n i _; simp [formAux]
  | succ k ih =>
    intro e n i hn
    show ((e &&& 1) * n ^^^ (formAux k (e >>> 1) n <<< 4)).testBit i = _
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, ih _ _ _ hn, Nat.testBit_shiftRight]
    have h1 : ((e &&& 1) * n).testBit i = (e.testBit 0 && n.testBit i) := by
      rw [Nat.and_one_is_mod, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one e with h | h <;> simp [h]
    rw [h1]
    by_cases hi : i < 4
    · have h0 : i / 4 = 0 := by omega
      have h2 : i % 4 = i := by omega
      have h3 : ¬ (i ≥ 4) := by omega
      simp [h0, h2, h3]
    · have h0 : i / 4 = (i - 4) / 4 + 1 := by omega
      have h2 : (i - 4) % 4 = i % 4 := by omega
      have h3 : i ≥ 4 := by omega
      have h4 : n.testBit i = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (show n < 2 ^ 4 from hn) (Nat.pow_le_pow_right (by decide : 2 > 0) h3))
      simp [h0, h2, h3, h4, Nat.add_comm 1]

theorem bitF_form (e n i : ℕ) :
    bitF (form e n) i = if i / 4 < 10 then bitF e (i / 4) * bitF n (i % 4) else 0 := by
  have hn : n &&& 15 < 16 := lt_of_le_of_lt Nat.and_le_right (by decide)
  have hb : (n &&& 15).testBit (i % 4) = n.testBit (i % 4) := by
    have : i % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [show (15 : ℕ) = 2 ^ 4 - 1 from rfl, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    simp [this]
  unfold form bitF
  show (if (formAux 10 e (n &&& 15)).testBit i then (1 : ZMod 2) else 0) = _
  rw [testBit_formAux 10 e _ i hn, hb]
  by_cases h : i / 4 < 10 <;> cases e.testBit (i / 4) <;> cases n.testBit (i % 4) <;> simp [h]

theorem sum_range_mul_four {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ i ∈ Finset.range (m * 4), f i =
      ∑ b ∈ Finset.range m, ∑ j ∈ Finset.range 4, f (4 * b + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ _ m, Nat.mul_comm m 4]

theorem bitF_succ (e b : ℕ) : bitF e (b + 1) = bitF (e / 2) b := by
  unfold bitF
  rw [Nat.testBit_succ]

theorem selSum_eq_sum {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] :
    ∀ (l : List M) (e N : ℕ), l.length ≤ N →
      selSum l e = ∑ b ∈ Finset.range N, bitF e b • l.getD b 0
  | [], e, N, _ => by simp [selSum]
  | x :: xs, e, 0, h => by simp at h
  | x :: xs, e, N + 1, h => by
    rw [Finset.sum_range_succ', selSum, selSum_eq_sum xs (e / 2) N (by simpa using h)]
    simp only [bitF_succ, List.getD_cons_succ, List.getD_cons_zero]
    rw [add_comm]
    congr 1
    unfold bitF
    split <;> simp

theorem forall₂_of_forall_exists {α β : Type*} {R : α → β → Prop} :
    ∀ (l : List β), (∀ k ∈ l, ∃ X, R X k) → ∃ Xs : List α, List.Forall₂ R Xs l
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | k :: ks, h => by
    obtain ⟨X, hX⟩ := h k List.mem_cons_self
    obtain ⟨Xs, hXs⟩ := forall₂_of_forall_exists ks (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    exact ⟨X :: Xs, List.Forall₂.cons hX hXs⟩

/-- The relation between a chosen codeword and its matrix code. -/
def LiftRel (C : Submodule (ZMod 2) Mat56) (X : Mat56) (k : ℕ) : Prop :=
  X ∈ C ∧ bottom X = toMat 4 4 k ∧ X 0 4 = 0 ∧ X 0 5 = 0

theorem liftRel_mem {C : Submodule (ZMod 2) Mat56} {Xs : List Mat56} {Kb : List ℕ}
    (h : List.Forall₂ (LiftRel C) Xs Kb) : ∀ X ∈ Xs, X ∈ C := by
  induction h with
  | nil => simp
  | cons hX _ ih =>
    intro Y hY
    rcases List.mem_cons.1 hY with rfl | hY
    · exact hX.1
    · exact ih Y hY

theorem liftRel_bottom {C : Submodule (ZMod 2) Mat56} {Xs : List Mat56} {Kb : List ℕ}
    (h : List.Forall₂ (LiftRel C) Xs Kb) : Xs.map bottom = Kb.map (toMat 4 4) := by
  induction h with
  | nil => rfl
  | cons hX _ ih => simp [hX.2.1, ih]

theorem liftRel_tail {C : Submodule (ZMod 2) Mat56} {Xs : List Mat56} {Kb : List ℕ}
    (h : List.Forall₂ (LiftRel C) Xs Kb) :
    ∀ e, selSum Xs e 0 4 = 0 ∧ selSum Xs e 0 5 = 0 := by
  induction h with
  | nil => intro e; simp [selSum]
  | cons hX _ ih =>
    intro e
    have := ih (e / 2)
    simp only [selSum, Matrix.add_apply, this.1, this.2, add_zero]
    split <;> simp [hX.2.2.1, hX.2.2.2]

theorem top_selSum_dotProduct (Xs : List Mat56) (e : ℕ) (hl : Xs.length ≤ 10)
    (v : Fin 4 → ZMod 2) :
    top (selSum Xs e) ⬝ᵥ v = ∑ b ∈ Finset.range 10, bitF e b * (top (Xs.getD b 0) ⬝ᵥ v) := by
  rw [selSum_eq_sum Xs e 10 hl, map_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_dotProduct, smul_eq_mul]

/-- The value of `form e n` under the assignment given by the top rows `x b` of codewords. -/
theorem ev_form (x : ℕ → Fin 4 → ZMod 2) (e n : ℕ) :
    ev (fun i => x (i / 4) ⟨i % 4, Nat.mod_lt _ (by decide)⟩) (form e n) =
      ∑ b ∈ Finset.range 10, bitF e b * (x b ⬝ᵥ toVec 4 n) := by
  unfold ev
  rw [show (64 : ℕ) = 16 * 4 from rfl, sum_range_mul_four,
    show (16 : ℕ) = 10 + 6 from rfl, Finset.sum_range_add]
  have hz : ∑ b ∈ Finset.range 6, ∑ j ∈ Finset.range 4,
      bitF (form e n) (4 * (10 + b) + j) *
        x ((4 * (10 + b) + j) / 4) ⟨(4 * (10 + b) + j) % 4, Nat.mod_lt _ (by decide)⟩ = 0 := by
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have hlt : ¬ ((4 * (10 + b) + j) / 4 < 10) := by omega
    rw [bitF_form]
    simp only [hlt, ite_false, zero_mul]
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' := Finset.mem_range.1 hb
  have key : ∀ (j : ℕ) (hj : j < 4), bitF (form e n) (4 * b + j) *
      x ((4 * b + j) / 4) ⟨(4 * b + j) % 4, Nat.mod_lt _ (by decide)⟩ =
        bitF e b * (x b ⟨j, hj⟩ * toVec 4 n ⟨j, hj⟩) := by
    intro j hj
    have h1 : (4 * b + j) / 4 = b := by omega
    have h2 : (4 * b + j) % 4 = j := by omega
    rw [bitF_form]
    simp only [h1, h2, hb', ite_true]
    unfold toVec
    ring
  rw [dotProduct, Finset.sum_range, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => key j j.2

theorem sat_core {Kb : List ℕ} {wit : List (ℕ × ℕ × ℕ)} {fuel cert : ℕ}
    (h : satOk Kb wit fuel cert = true) {C : Submodule (ZMod 2) Mat56} (hC : IsCode C)
    (hK : ∀ k ∈ Kb, ∃ X ∈ C, bottom X = toMat 4 4 k ∧ X 0 4 = 0 ∧ X 0 5 = 0) : False := by
  unfold satOk at h
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨hlen, hlt⟩, hwit⟩, href⟩ := h
  obtain ⟨Xs, hXs⟩ := forall₂_of_forall_exists (R := LiftRel C) Kb
    (fun k hk => by obtain ⟨X, h1, h2⟩ := hK k hk; exact ⟨X, h1, h2⟩)
  have hXl : Xs.length ≤ 10 := hXs.length_eq ▸ hlen
  obtain ⟨c, hc, hc1, hc2⟩ := refutes_sound href
    (fun i => top (Xs.getD (i / 4) 0) ⟨i % 4, Nat.mod_lt _ (by decide)⟩)
  obtain ⟨⟨e, n1, n2⟩, hw, rfl⟩ := List.mem_map.1 hc
  have hwo := hwit _ hw
  unfold witOk at hwo
  simp only [Bool.and_eq_true, nz_iff, kills_iff, Bool.not_eq_true', Nat.blt_eq] at hwo
  obtain ⟨⟨⟨⟨⟨⟨⟨hnz, hk1⟩, hk2⟩, hn1⟩, hn2⟩, hne⟩, hl1⟩, hl2⟩ := hwo
  have hne' : n1 ≠ n2 := by
    intro h; rw [← eqN_iff] at h; rw [h] at hne; exact Bool.noConfusion hne
  simp only at hc1 hc2
  rw [ev_form (fun b => top (Xs.getD b 0)), ← top_selSum_dotProduct Xs e hXl] at hc1 hc2
  have hbot : bottom (selSum Xs e) = toMat 4 4 (xorSel Kb e) := by
    rw [map_selSum, liftRel_bottom hXs, toMat_xorSel]
  have hY : selSum Xs e = 0 := by
    refine hC.eq_zero_of_kills (selSum_mem (liftRel_mem hXs) e)
      (n1 := toVec 4 n1) (n2 := toVec 4 n2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (liftRel_tail hXs e).1 (liftRel_tail hXs e).2
    · rwa [Ne, toVec_eq_zero_iff hl1]
    · rwa [Ne, toVec_eq_zero_iff hl2]
    · exact fun h => hne' (toVec_inj hl1 hl2 h)
    · rw [hbot]; exact hk1
    · rw [hbot]; exact hk2
    · rcases zmod2_cases (top (selSum Xs e) ⬝ᵥ toVec 4 n1) with h | h
      · exact h
      · exact absurd h hc1
    · rcases zmod2_cases (top (selSum Xs e) ⬝ᵥ toVec 4 n2) with h | h
      · exact h
      · exact absurd h hc2
  rw [hY, map_zero] at hbot
  exact hnz ((toMat_eq_zero_iff (xorSel_lt (k := 4 * 4) (fun x hx => hlt x hx) e)).1 hbot.symm)

/-- The same obstruction after a left-right equivalence. -/
theorem sat_core_lr {Kb : List ℕ} {wit : List (ℕ × ℕ × ℕ)} {fuel cert : ℕ}
    (h : satOk Kb wit fuel cert = true) {A B : ℕ} (hA : isInv A = true) (hB : isInv B = true)
    {C : Submodule (ZMod 2) Mat56} (hC : IsCode C)
    (hK : ∀ k ∈ Kb, ∃ X ∈ C, bottom X = toMat 4 4 (mm (mm A k) B) ∧ X 0 4 = 0 ∧ X 0 5 = 0) :
    False := by
  rw [isInv_iff] at hA hB
  have hA' : IsUnit (toMat 4 4 A)⁻¹ := by
    rw [Matrix.isUnit_nonsing_inv_iff]; exact hA
  have hB' : IsUnit (toMat 4 4 B)⁻¹ := by
    rw [Matrix.isUnit_nonsing_inv_iff]; exact hB
  refine sat_core h (hC.map_lr hA' hB') fun k hk => ?_
  obtain ⟨X, hX, hb, h4, h5⟩ := hK k hk
  refine ⟨lr _ _ X, Submodule.mem_map_of_mem hX, ?_, ?_, ?_⟩
  · rw [bottom_lr, hb, toMat_mm, toMat_mm, ← mul_assoc, ← mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hA), one_mul, mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hB), mul_one]
  · rw [lr_apply_zero_four, h4]
  · rw [lr_apply_zero_five, h5]

end CounterexampleEtzion
