module

public import CounterexampleEtzion.Lemmas.Bits

@[expose] public section

/-!
# Mathlib meaning of the executable checkers

Each lemma links a Boolean checker of `Lemmas/Checkers.lean` to the Mathlib statement it decides.
Matrix codes are decoded with `toMat 4 4`, vectors with `toVec 4`.
-/

namespace CounterexampleEtzion

open Matrix

/-! ### Bit-level helpers -/

private theorem land_eq (x y : ℕ) : Nat.land x y = x &&& y := rfl

private theorem lor_eq (x y : ℕ) : Nat.lor x y = x ||| y := rfl

private theorem shr_eq (x k : ℕ) : Nat.shiftRight x k = x >>> k := rfl

private theorem shl_eq (x k : ℕ) : Nat.shiftLeft x k = x <<< k := rfl

private theorem bitF_and (x y i : ℕ) : bitF (x &&& y) i = bitF x i * bitF y i := by
  unfold bitF
  rw [Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> simp

private theorem bitF_shiftRight (x k i : ℕ) : bitF (x >>> k) i = bitF x (k + i) := by
  unfold bitF
  rw [Nat.testBit_shiftRight]

private theorem bitF_ite (x k b i : ℕ) :
    bitF (if x.testBit k then b else 0) i = bitF x k * bitF b i := by
  unfold bitF
  cases x.testBit k <;> simp

private theorem bitAt_mul (r k b : ℕ) :
    Nat.mul (bitAt r k) b = if r.testBit k then b else 0 := by
  unfold bitAt
  rw [land_eq, shr_eq, Nat.and_one_is_mod, Nat.mul_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (r / 2 ^ k) with h | h <;> simp [h]

private theorem cast_eq_zero_of_le_one {m : ℕ} (h : m ≤ 1) : ((m : ℕ) : ZMod 2) = 0 ↔ m = 0 := by
  interval_cases m <;> decide

private theorem cast_eq_one_of_le_one {m : ℕ} (h : m ≤ 1) : ((m : ℕ) : ZMod 2) = 1 ↔ m = 1 := by
  interval_cases m <;> decide

private theorem xorSel4 (a b c d e : ℕ) :
    xorSel [a, b, c, d] e = (if e.testBit 0 then a else 0) ^^^ ((if e.testBit 1 then b else 0) ^^^
      ((if e.testBit 2 then c else 0) ^^^ (if e.testBit 3 then d else 0))) := by
  rw [xorSel_cons, xorSel_cons, xorSel_cons, xorSel_cons]
  simp only [Nat.testBit_div_two, xorSel, Nat.xor_zero]

/-! ### Generic primitives -/

theorem nz_iff (x : ℕ) : nz x = true ↔ x ≠ 0 := by
  unfold nz
  rw [Nat.ble_eq]
  omega

theorem eqN_iff (x y : ℕ) : eqN x y = true ↔ x = y := by
  unfold eqN
  exact Nat.beq_eq_true_eq x y ▸ Iff.rfl

theorem memN_iff (x : ℕ) (l : List ℕ) : memN x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memN]
  | cons y ys ih => simp [memN, eqN_iff, ih]

theorem allZip_iff {α β : Type} (f : α → β → Bool) (l₁ : List α) (l₂ : List β) :
    allZip f l₁ l₂ = true ↔ List.Forall₂ (fun a b => f a b = true) l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [allZip]
  | cons a as ih => cases l₂ <;> simp [allZip, ih]

theorem mem_scanDesc (p : ℕ → Bool) (base n x : ℕ) :
    x ∈ scanDesc p base n ↔ base ≤ x ∧ x < base + n ∧ p x = true := by
  induction n with
  | zero => simp [scanDesc]; omega
  | succ n ih =>
    unfold scanDesc
    cases h : p (base + n)
    · simp only [Bool.cond_false, ih]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, h3⟩
        rcases Nat.lt_or_ge x (base + n) with h4 | h4
        · exact h4
        · have : x = base + n := by omega
          rw [this, h] at h3
          exact absurd h3 (by simp)
    · simp only [Bool.cond_true, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨by omega, by omega, h⟩
        · exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.lt_or_ge x (base + n) with h4 | h4
        · exact Or.inr ⟨h1, h4, h3⟩
        · exact Or.inl (by omega)

theorem inSpan_iff (x : ℕ) (l : List ℕ) : inSpan x l = true ↔ ∃ c, x = xorSel l c := by
  induction l generalizing x with
  | nil => simp [inSpan, eqN_iff, xorSel]
  | cons s ss ih =>
    simp only [inSpan, Bool.or_eq_true, ih, natXor_eq, xorSel_cons]
    constructor
    · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
      · refine ⟨2 * c, ?_⟩
        simp [hc, Nat.testBit_zero]
      · refine ⟨2 * c + 1, ?_⟩
        have : (2 * c + 1) / 2 = c := by omega
        simp only [this, ← hc, Nat.testBit_zero]
        simp [Nat.xor_comm x s]
    · rintro ⟨c, hc⟩
      by_cases h : c.testBit 0
      · right
        refine ⟨c / 2, ?_⟩
        rw [hc]
        simp [h, Nat.xor_comm s]
      · left
        refine ⟨c / 2, ?_⟩
        rw [hc]
        simp [h]

/-- `inv4`: no nonzero selection of the four numbers XORs to zero. -/
theorem inv4_iff (a b c d : ℕ) :
    inv4 a b c d = true ↔ ∀ e, e < 16 → e ≠ 0 → xorSel [a, b, c, d] e ≠ 0 := by
  simp only [inv4, Bool.and_eq_true, nz_iff, natXor_eq, xorSel4]
  constructor
  · intro h e he he0
    interval_cases e <;>
      simp_all [Nat.testBit_eq_decide_div_mod_eq, Nat.xor_assoc]
  · intro h
    have h1 := h 1 (by norm_num) (by norm_num)
    have h2 := h 2 (by norm_num) (by norm_num)
    have h3 := h 3 (by norm_num) (by norm_num)
    have h4 := h 4 (by norm_num) (by norm_num)
    have h5 := h 5 (by norm_num) (by norm_num)
    have h6 := h 6 (by norm_num) (by norm_num)
    have h7 := h 7 (by norm_num) (by norm_num)
    have h8 := h 8 (by norm_num) (by norm_num)
    have h9 := h 9 (by norm_num) (by norm_num)
    have h10 := h 10 (by norm_num) (by norm_num)
    have h11 := h 11 (by norm_num) (by norm_num)
    have h12 := h 12 (by norm_num) (by norm_num)
    have h13 := h 13 (by norm_num) (by norm_num)
    have h14 := h 14 (by norm_num) (by norm_num)
    have h15 := h 15 (by norm_num) (by norm_num)
    clear h
    simp only [Nat.xor_assoc]
    simp [Nat.testBit_eq_decide_div_mod_eq] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
      h15⟩

/-! ### Parity -/

theorem par4_le_one (x : ℕ) : par4 x ≤ 1 := by
  unfold par4
  rw [land_eq]
  exact Nat.and_le_right

theorem par16_le_one (x : ℕ) : par16 x ≤ 1 := by
  exact par4_le_one _

theorem par4_cast (x : ℕ) : ((par4 x : ℕ) : ZMod 2) = ∑ i : Fin 4, bitF x i := by
  have h := bitAt_cast (Nat.xor (Nat.xor x (Nat.shiftRight x 1))
    (Nat.xor (Nat.shiftRight x 2) (Nat.shiftRight x 3))) 0
  have h' : par4 x = bitAt (Nat.xor (Nat.xor x (Nat.shiftRight x 1))
    (Nat.xor (Nat.shiftRight x 2) (Nat.shiftRight x 3))) 0 := rfl
  rw [h', h]
  simp only [natXor_eq, shr_eq, bitF_xor, bitF_shiftRight, Fin.sum_univ_four]
  simp
  ring

private theorem bitF_fifteen {j : ℕ} (hj : j < 4) : bitF 15 j = 1 := by
  interval_cases j <;> decide

theorem par16_cast (x : ℕ) : ((par16 x : ℕ) : ZMod 2) = ∑ i : Fin 16, bitF x i := by
  unfold par16
  rw [par4_cast]
  simp only [natXor_eq, shr_eq, land_eq, bitF_and, bitF_xor, bitF_shiftRight, Fin.sum_univ_four]
  simp [Fin.sum_univ_succ, bitF_fifteen]
  ring

/-! ### Binary `4 × 4` matrices -/

private theorem row_lt (M i : ℕ) : row M i < 2 ^ 4 := by
  unfold row
  rw [land_eq]
  exact lt_of_le_of_lt Nat.and_le_right (by norm_num)

private theorem bitF_row (M i : ℕ) {j : ℕ} (hj : j < 4) :
    bitF (row M i) j = bitF M (4 * i + j) := by
  unfold row
  rw [land_eq, shr_eq, bitF_and, bitF_shiftRight, bitF_fifteen hj, mul_one]

private theorem toMat_apply (x : ℕ) (i j : Fin 4) :
    toMat 4 4 x i j = bitF x (4 * (i : ℕ) + (j : ℕ)) := rfl

theorem toMat_idMask : toMat 4 4 idMask = 1 := by
  ext i j
  rw [toMat_apply]
  fin_cases i <;> fin_cases j <;> decide

private theorem toVec_xorSel_rows (x e : ℕ) :
    toVec 4 (xorSel [row x 0, row x 1, row x 2, row x 3] e) = toVec 4 e ᵥ* toMat 4 4 x := by
  ext j
  have hj := j.isLt
  simp only [xorSel4, toVec, bitF_xor, bitF_ite, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
    toMat_apply, bitF_row _ _ hj]
  simp
  ring

/-- `isInv` decides invertibility. -/
theorem isInv_iff (x : ℕ) : isInv x = true ↔ IsUnit (toMat 4 4 x) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Ne, ← Matrix.exists_vecMul_eq_zero_iff]
  unfold isInv
  rw [inv4_iff]
  have hlt : ∀ e, xorSel [row x 0, row x 1, row x 2, row x 3] e < 2 ^ 4 := fun e =>
    xorSel_lt (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> exact row_lt _ _) e
  constructor
  · rintro h ⟨v, hv, hv0⟩
    refine h (ofVec v) (ofVec_lt v) ?_ ?_
    · intro h0
      apply hv
      rw [← toVec_ofVec v, h0, toVec_zero]
    · rw [← toVec_eq_zero_iff (hlt _), toVec_xorSel_rows, toVec_ofVec, hv0]
  · intro h e he he0 h0
    apply h
    refine ⟨toVec 4 e, ?_, ?_⟩
    · rwa [Ne, toVec_eq_zero_iff (n := 4) he]
    · rw [← toVec_xorSel_rows, h0, toVec_zero]

private theorem bitF_rowMul (r b0 b1 b2 b3 j : ℕ) :
    bitF (rowMul r b0 b1 b2 b3) j =
      bitF r 0 * bitF b0 j + bitF r 1 * bitF b1 j + bitF r 2 * bitF b2 j + bitF r 3 * bitF b3 j := by
  unfold rowMul
  simp only [natXor_eq, bitF_xor, bitAt_mul, bitF_ite]
  ring

private theorem rowMul_lt (r : ℕ) {b0 b1 b2 b3 : ℕ} (h0 : b0 < 2 ^ 4) (h1 : b1 < 2 ^ 4)
    (h2 : b2 < 2 ^ 4) (h3 : b3 < 2 ^ 4) : rowMul r b0 b1 b2 b3 < 2 ^ 4 := by
  unfold rowMul
  simp only [natXor_eq, bitAt_mul]
  refine Nat.xor_lt_two_pow (Nat.xor_lt_two_pow ?_ ?_) (Nat.xor_lt_two_pow ?_ ?_) <;>
    split <;> first | assumption | norm_num

private theorem bitF_pack {r0 r1 r2 r3 : ℕ} (h0 : r0 < 2 ^ 4) (h1 : r1 < 2 ^ 4) (h2 : r2 < 2 ^ 4)
    (h3 : r3 < 2 ^ 4) (i j : Fin 4) :
    bitF (r0 ||| r1 <<< 4 ||| (r2 <<< 8 ||| r3 <<< 12)) (4 * (i : ℕ) + (j : ℕ)) =
      bitF (![r0, r1, r2, r3] i) j := by
  have key : ∀ {r : ℕ}, r < 2 ^ 4 → ∀ m, 4 ≤ m → r.testBit m = false := fun {r} hr m hm =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) hm))
  have k0 := key h0
  have k1 := key h1
  have k2 := key h2
  have k3 := key h3
  unfold bitF
  congr 1
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_shiftLeft]
  fin_cases i <;> fin_cases j <;> simp [k0, k1, k2]

/-- `mm` is matrix multiplication. -/
theorem toMat_mm (a b : ℕ) : toMat 4 4 (mm a b) = toMat 4 4 a * toMat 4 4 b := by
  ext i j
  have hj := j.isLt
  simp only [toMat_apply, Matrix.mul_apply, Fin.sum_univ_four]
  unfold mm mm4
  simp only [lor_eq, shl_eq]
  rw [bitF_pack (rowMul_lt _ (row_lt _ _) (row_lt _ _) (row_lt _ _) (row_lt _ _))
    (rowMul_lt _ (row_lt _ _) (row_lt _ _) (row_lt _ _) (row_lt _ _))
    (rowMul_lt _ (row_lt _ _) (row_lt _ _) (row_lt _ _) (row_lt _ _))
    (rowMul_lt _ (row_lt _ _) (row_lt _ _) (row_lt _ _) (row_lt _ _)) i j]
  fin_cases i <;> simp [bitF_rowMul, bitF_row _ _ hj, bitF_row]

theorem mm_lt (a b : ℕ) : mm a b < 2 ^ 16 := by
  unfold mm mm4
  simp only [lor_eq, shl_eq]
  have h := fun r => rowMul_lt r (row_lt b 0) (row_lt b 1) (row_lt b 2) (row_lt b 3)
  refine Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_) (Nat.or_lt_two_pow ?_ ?_)
  · exact lt_of_lt_of_le (h _) (by norm_num)
  · exact lt_of_lt_of_le (Nat.shiftLeft_lt (h _)) (by norm_num)
  · exact lt_of_lt_of_le (Nat.shiftLeft_lt (h _)) (by norm_num)
  · exact Nat.shiftLeft_lt (h _)

private theorem par4_row_eq_zero (M n : ℕ) (i : Fin 4) :
    eqN (par4 (row M i &&& n)) 0 = true ↔ (toMat 4 4 M *ᵥ toVec 4 n) i = 0 := by
  rw [eqN_iff, ← cast_eq_zero_of_le_one (par4_le_one _), par4_cast]
  simp only [bitF_and, Matrix.mulVec, dotProduct, toMat_apply, toVec]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [bitF_row _ _ (Fin.isLt _)]

/-- `kills` decides `M *ᵥ n = 0`. -/
theorem kills_iff (M n : ℕ) : kills M n = true ↔ toMat 4 4 M *ᵥ toVec 4 n = 0 := by
  unfold kills
  rw [funext_iff]
  simp only [land_eq, Bool.and_eq_true, Fin.forall_fin_succ, Pi.zero_apply]
  have h0 := par4_row_eq_zero M n 0
  have h1 := par4_row_eq_zero M n 1
  have h2 := par4_row_eq_zero M n 2
  have h3 := par4_row_eq_zero M n 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl] at h0 h1 h2 h3
  simp [h0, h1, h2, h3, and_assoc]

/-- `dot` is the Frobenius (trace) form. -/
theorem dot_cast (a b : ℕ) :
    ((dot a b : ℕ) : ZMod 2) = Matrix.trace (toMat 4 4 a * (toMat 4 4 b)ᵀ) := by
  unfold dot
  rw [par16_cast]
  simp only [land_eq, bitF_and, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    toMat_apply, Fin.sum_univ_four]
  simp [Fin.sum_univ_succ]
  ring

theorem dot_le_one (a b : ℕ) : dot a b ≤ 1 := by
  exact par16_le_one _

end CounterexampleEtzion
