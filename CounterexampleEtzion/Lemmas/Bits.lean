module

public import Mathlib
public import CounterexampleEtzion.Lemmas.Checkers

@[expose] public section

/-!
# Bitmask encodings and their Mathlib meaning

`bitF`, `toVec` and `toMat` decode a natural number into an element, a vector and a matrix over
`𝔽₂ = ZMod 2`; `ofVec` and `ofMat` encode back. `selSum` is the Mathlib counterpart of the
checker `xorSel`: the sum of the members of a list selected by the bits of a number.
-/

namespace CounterexampleEtzion

/-- Bit `i` of `x`, as an element of `𝔽₂`. -/
def bitF (x i : ℕ) : ZMod 2 := if x.testBit i then 1 else 0

/-- The vector of `𝔽₂ ^ n` with code `x`: entry `j` is bit `j`. -/
def toVec (n x : ℕ) : Fin n → ZMod 2 := fun j => bitF x j

/-- The `m × n` matrix over `𝔽₂` with code `x`: entry `(i, j)` is bit `n * i + j`. -/
def toMat (m n x : ℕ) : Matrix (Fin m) (Fin n) (ZMod 2) := Matrix.of fun i j => bitF x (n * i + j)

/-- The code of a vector. -/
def ofVec {n : ℕ} (v : Fin n → ZMod 2) : ℕ := ∑ j : Fin n, (v j).val * 2 ^ (j : ℕ)

/-- The code of a matrix. -/
def ofMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin n, (M i j).val * 2 ^ (n * (i : ℕ) + (j : ℕ))

/-- The sum of the members of `l` selected by the bits of `c` (bit `a` selects `l[a]`). -/
def selSum {M : Type*} [AddCommMonoid M] : List M → ℕ → M
  | [], _ => 0
  | x :: xs, c => (if c.testBit 0 then x else 0) + selSum xs (c / 2)

/-! ### Bits -/

theorem bitF_zero (i : ℕ) : bitF 0 i = 0 := by
  simp [bitF]

theorem bitF_xor (x y i : ℕ) : bitF (x ^^^ y) i = bitF x i + bitF y i := by
  unfold bitF
  rw [Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide

theorem bitF_eq_one_iff (x i : ℕ) : bitF x i = 1 ↔ x.testBit i = true := by
  unfold bitF
  cases x.testBit i <;> decide

theorem bitF_eq_zero_iff (x i : ℕ) : bitF x i = 0 ↔ x.testBit i = false := by
  unfold bitF
  cases x.testBit i <;> decide

theorem bitAt_eq (x i : ℕ) : bitAt x i = if x.testBit i then 1 else 0 := by
  have h : bitAt x i = x / 2 ^ i % 2 := by
    show (x >>> i) &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rw [h, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h' | h' <;> simp [h']

/-- `bitAt` is `bitF`. -/
theorem bitAt_cast (x i : ℕ) : ((bitAt x i : ℕ) : ZMod 2) = bitF x i := by
  rw [bitAt_eq]
  unfold bitF
  cases x.testBit i <;> simp

theorem bitAt_le_one (x i : ℕ) : bitAt x i ≤ 1 := by
  rw [bitAt_eq]
  split <;> omega

/-- The checker's `Nat.xor` is `^^^`. -/
theorem natXor_eq (x y : ℕ) : Nat.xor x y = x ^^^ y := rfl

/-! ### Vectors -/

theorem toVec_zero (n : ℕ) : toVec n 0 = 0 := by
  funext j
  simp [toVec, bitF_zero]

theorem toVec_xor (n x y : ℕ) : toVec n (x ^^^ y) = toVec n x + toVec n y := by
  funext j
  simp [toVec, bitF_xor]

theorem ofVec_succ {n : ℕ} (v : Fin (n + 1) → ZMod 2) :
    ofVec v = (v 0).val + 2 * ofVec (fun i : Fin n => v i.succ) := by
  simp only [ofVec, Fin.sum_univ_succ, Finset.mul_sum, Fin.val_zero, pow_zero, mul_one,
    Fin.val_succ, pow_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

theorem testBit_ofVec {n : ℕ} (v : Fin n → ZMod 2) (k : ℕ) :
    (ofVec v).testBit k = if h : k < n then decide (v ⟨k, h⟩ = 1) else false := by
  induction n generalizing k with
  | zero => simp [ofVec]
  | succ n ih =>
    rw [ofVec_succ]
    have hv : (v 0).val < 2 := ZMod.val_lt (v 0)
    cases k with
    | zero =>
      rw [Nat.testBit_zero]
      have : ((v 0).val + 2 * ofVec (fun i : Fin n => v i.succ)) % 2 = (v 0).val := by omega
      rw [this]
      simp only [Nat.zero_lt_succ, ↓reduceDIte]
      change decide ((v 0).val = 1) = decide (v 0 = 1)
      generalize v 0 = a
      fin_cases a <;> decide
    | succ k =>
      rw [Nat.testBit_succ]
      have : ((v 0).val + 2 * ofVec (fun i : Fin n => v i.succ)) / 2
          = ofVec (fun i : Fin n => v i.succ) := by omega
      rw [this, ih]
      by_cases h : k < n
      · simp only [h, ↓reduceDIte, Nat.add_lt_add_iff_right]
        rfl
      · simp [h]

theorem toVec_ofVec {n : ℕ} (v : Fin n → ZMod 2) : toVec n (ofVec v) = v := by
  funext j
  simp only [toVec, bitF, testBit_ofVec, j.isLt, ↓reduceDIte, Fin.eta]
  generalize v j = a
  fin_cases a <;> rfl

theorem ofVec_lt {n : ℕ} (v : Fin n → ZMod 2) : ofVec v < 2 ^ n := by
  induction n with
  | zero => simp [ofVec]
  | succ n ih =>
    rw [ofVec_succ]
    have h1 := ih (fun i => v i.succ)
    have h2 := ZMod.val_lt (v 0)
    rw [pow_succ]
    omega

theorem toVec_inj {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) (h : toVec n x = toVec n y) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have := congrFun h ⟨i, hi⟩
    simp only [toVec, bitF] at this
    cases hx' : x.testBit i <;> cases hy' : y.testBit i <;> simp_all
  · have hle : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx hle),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy hle)]

theorem toVec_eq_zero_iff {n x : ℕ} (hx : x < 2 ^ n) : toVec n x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact toVec_inj hx (Nat.two_pow_pos n) (by rw [h, toVec_zero])
  · rintro rfl
    exact toVec_zero n

/-! ### Matrices -/

theorem toMat_zero (m n : ℕ) : toMat m n 0 = 0 := by
  ext i j
  simp [toMat, bitF_zero]

theorem toMat_xor (m n x y : ℕ) : toMat m n (x ^^^ y) = toMat m n x + toMat m n y := by
  ext i j
  simp [toMat, bitF_xor]

theorem toMat_apply_eq (m n x : ℕ) (i : Fin m) (j : Fin n) :
    toMat m n x i j = toVec (m * n) x (finProdFinEquiv (i, j)) := by
  simp [toMat, toVec, finProdFinEquiv_apply_val, add_comm]

theorem ofMat_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ofMat M = ofVec (fun k : Fin (m * n) =>
      M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
  unfold ofMat ofVec
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_
  simp [finProdFinEquiv_apply_val, add_comm]

theorem toMat_eq_toMat_iff (m n x y : ℕ) :
    toMat m n x = toMat m n y ↔ toVec (m * n) x = toVec (m * n) y := by
  constructor
  · intro h
    funext k
    have := congrFun (congrFun h (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
    rw [toMat_apply_eq, toMat_apply_eq, Prod.mk.eta, Equiv.apply_symm_apply] at this
    exact this
  · intro h
    ext i j
    rw [toMat_apply_eq, toMat_apply_eq, h]

theorem toMat_ofMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) : toMat m n (ofMat M) = M := by
  ext i j
  rw [toMat_apply_eq, ofMat_eq, toVec_ofVec]
  simp

theorem ofMat_lt {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) : ofMat M < 2 ^ (m * n) := by
  rw [ofMat_eq]
  exact ofVec_lt _

theorem toMat_eq_zero_iff {m n x : ℕ} (hx : x < 2 ^ (m * n)) : toMat m n x = 0 ↔ x = 0 := by
  rw [← toMat_zero m n, toMat_eq_toMat_iff, toVec_zero, toVec_eq_zero_iff hx]

theorem toMat_inj {m n x y : ℕ} (hx : x < 2 ^ (m * n)) (hy : y < 2 ^ (m * n))
    (h : toMat m n x = toMat m n y) : x = y := by
  rw [toMat_eq_toMat_iff] at h
  exact toVec_inj hx hy h

/-- A matrix code only matters through its low `m * n` bits. -/
theorem toMat_mod (m n x : ℕ) : toMat m n (x % 2 ^ (m * n)) = toMat m n x := by
  ext i j
  simp only [toMat, Matrix.of_apply, bitF, Nat.testBit_mod_two_pow]
  have : n * (i : ℕ) + j < m * n := by
    have := (finProdFinEquiv (i, j)).isLt
    rw [finProdFinEquiv_apply_val] at this
    simpa [add_comm] using this
  simp [this]

/-! ### Selected sums -/

section selSum

variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]

theorem selSum_zero (l : List M) : selSum l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [selSum, ih]

theorem selSum_xor (l : List M) (c d : ℕ) : selSum l (c ^^^ d) = selSum l c + selSum l d := by
  induction l generalizing c d with
  | nil => simp [selSum]
  | cons x xs ih =>
    simp only [selSum, Nat.testBit_xor, Nat.xor_div_two, ih]
    have hxx : x + x = 0 := by
      rw [← two_smul (ZMod 2) x]
      have : (2 : ZMod 2) = 0 := by decide
      rw [this, zero_smul]
    cases c.testBit 0 <;> cases d.testBit 0 <;> simp
    · abel
    · abel
    · rw [show x + selSum xs (c / 2) + (x + selSum xs (d / 2))
          = (x + x) + (selSum xs (c / 2) + selSum xs (d / 2)) by abel, hxx, zero_add]

theorem selSum_mem {S : Submodule (ZMod 2) M} {l : List M} (h : ∀ x ∈ l, x ∈ S) (c : ℕ) :
    selSum l c ∈ S := by
  induction l generalizing c with
  | nil => simp [selSum, S.zero_mem]
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [selSum]
    refine S.add_mem ?_ (ih h.2 _)
    split
    · exact h.1
    · exact S.zero_mem

omit [Module (ZMod 2) M] in
theorem selSum_cons_two_mul (x : M) (xs : List M) (c : ℕ) :
    selSum (x :: xs) (2 * c) = selSum xs c := by
  simp [selSum, Nat.testBit_zero]

theorem selSum_cons_one (x : M) (xs : List M) : selSum (x :: xs) 1 = x := by
  simp [selSum, selSum_zero]

theorem exists_selSum_of_mem {l : List M} {x : M} (hx : x ∈ l) :
    ∃ c, c < 2 ^ l.length ∧ x = selSum l c := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.1 hx with rfl | h
    · exact ⟨1, Nat.one_lt_two_pow (by simp), (selSum_cons_one _ _).symm⟩
    · obtain ⟨c, hc, rfl⟩ := ih h
      refine ⟨2 * c, ?_, (selSum_cons_two_mul _ _ _).symm⟩
      rw [List.length_cons, pow_succ]
      omega

theorem exists_selSum_of_mem_span {l : List M} {x : M}
    (h : x ∈ Submodule.span (ZMod 2) {y | y ∈ l}) : ∃ c, c < 2 ^ l.length ∧ x = selSum l c := by
  induction h using Submodule.span_induction with
  | mem y hy => exact exists_selSum_of_mem hy
  | zero => exact ⟨0, Nat.two_pow_pos _, (selSum_zero l).symm⟩
  | add y z _ _ hy hz =>
    obtain ⟨c, hc, rfl⟩ := hy
    obtain ⟨d, hd, rfl⟩ := hz
    exact ⟨c ^^^ d, Nat.xor_lt_two_pow hc hd, (selSum_xor l c d).symm⟩
  | smul a y _ hy =>
    obtain ⟨c, hc, rfl⟩ := hy
    fin_cases a
    · refine ⟨0, Nat.two_pow_pos _, ?_⟩
      rw [selSum_zero]
      exact zero_smul _ _
    · exact ⟨c, hc, (one_smul _ _)⟩

theorem map_selSum {N : Type*} [AddCommGroup N] [Module (ZMod 2) N] (f : M →ₗ[ZMod 2] N)
    (l : List M) (c : ℕ) : f (selSum l c) = selSum (l.map f) c := by
  induction l generalizing c with
  | nil => simp [selSum]
  | cons x xs ih =>
    simp only [selSum, List.map_cons, map_add, ih]
    split <;> simp

/-- Only the low `l.length` bits of the selector matter. -/
theorem selSum_mod (l : List M) (c : ℕ) : selSum l (c % 2 ^ l.length) = selSum l c := by
  induction l generalizing c with
  | nil => rfl
  | cons x xs ih =>
    simp only [selSum, List.length_cons]
    have hdiv : c % 2 ^ (xs.length + 1) / 2 = c / 2 % 2 ^ xs.length := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    simp [hdiv, ih]

end selSum

/-- `xorSel` in terms of `^^^`. -/
theorem xorSel_cons (b : ℕ) (bs : List ℕ) (c : ℕ) :
    xorSel (b :: bs) c = (if c.testBit 0 then b else 0) ^^^ xorSel bs (c / 2) := by
  show Nat.xor (Nat.mul (Nat.land c 1) b) (xorSel bs (Nat.shiftRight c 1)) = _
  have h1 : Nat.land c 1 = c % 2 := Nat.and_one_is_mod c
  have h2 : Nat.shiftRight c 1 = c / 2 := by
    show c >>> 1 = c / 2
    rw [Nat.shiftRight_eq_div_pow, pow_one]
  rw [h1, h2, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h]

/-- `xorSel` on matrix codes is `selSum` on matrices. -/
theorem toMat_xorSel (m n : ℕ) (l : List ℕ) (c : ℕ) :
    toMat m n (xorSel l c) = selSum (l.map (toMat m n)) c := by
  induction l generalizing c with
  | nil => simp [xorSel, selSum, toMat_zero]
  | cons b bs ih =>
    rw [xorSel_cons, toMat_xor, ih]
    simp only [List.map_cons, selSum]
    split <;> simp [toMat_zero]

theorem xorSel_lt {l : List ℕ} {k : ℕ} (h : ∀ x ∈ l, x < 2 ^ k) (c : ℕ) : xorSel l c < 2 ^ k := by
  induction l generalizing c with
  | nil => simp [xorSel]
  | cons b bs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [xorSel_cons]
    refine Nat.xor_lt_two_pow ?_ (ih h.2 _)
    split
    · exact h.1
    · exact Nat.two_pow_pos k

end CounterexampleEtzion
