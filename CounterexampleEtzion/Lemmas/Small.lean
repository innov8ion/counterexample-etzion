module

public import Mathlib
public import CounterexampleEtzion.Defs
public import CounterexampleEtzion.Lemmas.Bits

@[expose] public section

/-!
# The smaller diagrams `E₄` and `E₅` (arXiv:2608.08478v2, Remark 8)

Explicit binary codes attaining the bounds `2` and `6` at distance `3`: for `E₄` the span of
the two matrices printed in Remark 8, and for `E₅` the code of the paper's verification
package. Each nonzero member has rank at least `3`.
-/

namespace CounterexampleEtzion

theorem isFerrersDiagram_diagramE4 : IsFerrersDiagram 3 diagramE4 := by
  refine ⟨?_, by decide, ⟨0, rfl⟩⟩
  intro a b h
  revert a b
  decide

theorem isFerrersDiagram_diagramE5 : IsFerrersDiagram 4 diagramE5 := by
  refine ⟨?_, by decide, ⟨0, rfl⟩⟩
  intro a b h
  revert a b
  decide

theorem esBound_diagramE4 : esBound diagramE4 3 = 2 := by
  apply le_antisymm
  · exact (ciInf_le (OrderBot.bddBelow _) 0).trans (by decide)
  · exact le_ciInf (by decide)

theorem esBound_diagramE5 : esBound diagramE5 3 = 6 := by
  apply le_antisymm
  · exact (ciInf_le (OrderBot.bddBelow _) 0).trans (by decide)
  · exact le_ciInf (by decide)

/-! ### Helpers for the explicit codes -/

namespace Small

/-- A Boolean as an element of `𝔽₂`. -/
def bF (b : Bool) : ZMod 2 := if b then 1 else 0
theorem bF_and (a b : Bool) : bF (a && b) = bF a * bF b := by cases a <;> cases b <;> decide
theorem bF_xor (a b : Bool) : bF (a ^^ b) = bF a + bF b := by cases a <;> cases b <;> decide
theorem bF_true : bF true = 1 := rfl
theorem zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> decide

/-- The determinant over `𝔽₂` of the `3 × 3` minor (rows `r1 r2 r3`, columns `c1 c2 c3`) of
the matrix with code `x` (entry `(i, j)` is bit `n * i + j`, as in `toMat`). -/
def det3B (x n r1 r2 r3 c1 c2 c3 : ℕ) : Bool :=
  let a := fun r c => x.testBit (n * r + c)
  ((a r1 c1 && ((a r2 c2 && a r3 c3) ^^ (a r2 c3 && a r3 c2))) ^^
   (a r1 c2 && ((a r2 c1 && a r3 c3) ^^ (a r2 c3 && a r3 c1)))) ^^
   (a r1 c3 && ((a r2 c1 && a r3 c2) ^^ (a r2 c2 && a r3 c1)))

/-- A nonzero `3 × 3` minor gives rank at least three. -/
theorem rank_ge_three_of_det3B {m n x : ℕ} (r1 r2 r3 : Fin m) (c1 c2 c3 : Fin n)
    (h : det3B x n r1 r2 r3 c1 c2 c3 = true) : 3 ≤ (toMat m n x).rank := by
  let S := (toMat m n x).submatrix ![r1, r2, r3] ![c1, c2, c3]
  have hdet : S.det = 1 := by
    rw [← bF_true, ← h, Matrix.det_fin_three]
    simp only [det3B, bF_xor, bF_and, zmod2_sub_eq_add]
    simp only [S, Matrix.submatrix_apply, toMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one]
    unfold bitF bF
    ring
  have hrank : S.rank = 3 := by
    rw [Matrix.rank_of_isUnit S ((Matrix.isUnit_iff_isUnit_det S).2 (by rw [hdet]; exact isUnit_one))]
    simp
  rw [← hrank]
  exact Matrix.rank_submatrix_le _ _ _

section code

/- As in `Lemmas/Lower.lean`: resolve `AddCommGroup (ZMod 2)` through the ring structure for
the `selSum` lemmas. Scoped to this section, which holds only helpers. -/
attribute [local instance high] Ring.toAddCommGroup

/-- The span of the matrices with codes `gens` is supported on `c`, has minimum rank distance
at least `3`, and has dimension `gens.length`, given the support of each generator and rank at
least `3` for every nonzero `𝔽₂`-combination. -/
theorem code_of_gens {m n : ℕ} (c : Fin n → ℕ) (gens : List ℕ)
    (hsupp : ∀ g ∈ gens, ∀ i : Fin m, ∀ j : Fin n, c j ≤ (i : ℕ) → g.testBit (n * i + j) = false)
    (hrank : ∀ s, s ≠ 0 → s < 2 ^ gens.length → 3 ≤ (toMat m n (xorSel gens s)).rank) :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin m) (Fin n) (ZMod 2)),
      (∀ M ∈ C, SupportedOn c M) ∧ MinRankAtLeast C 3 ∧
        Module.finrank (ZMod 2) C = gens.length := by
  set L := gens.map (toMat m n) with hL
  have hLlen : L.length = gens.length := by simp [hL]
  have hrankL : ∀ s, s ≠ 0 → s < 2 ^ gens.length → 3 ≤ (selSum L s).rank := by
    intro s h0 h
    rw [hL, ← toMat_xorSel]
    exact hrank s h0 h
  have hne : ∀ s, s ≠ 0 → s < 2 ^ gens.length → selSum L s ≠ 0 := by
    intro s h0 h hz
    have := hrankL s h0 h
    rw [hz, Matrix.rank_zero] at this
    omega
  refine ⟨Submodule.span (ZMod 2) {y | y ∈ L}, ?_, ?_, ?_⟩
  · intro M hM
    induction hM using Submodule.span_induction with
    | mem y hy =>
      intro i j hij
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
      simp only [toMat, Matrix.of_apply]
      rw [bitF_eq_zero_iff]
      exact hsupp g hg i j hij
    | zero => intro i j _; rfl
    | add y z _ _ hy hz =>
      intro i j hij
      rw [Matrix.add_apply, hy i j hij, hz i j hij, add_zero]
    | smul a y _ hy =>
      intro i j hij
      rw [Matrix.smul_apply, hy i j hij, smul_zero]
  · intro M hM hM0
    obtain ⟨s, hs, rfl⟩ := exists_selSum_of_mem_span hM
    have h0 : s ≠ 0 := by
      rintro rfl
      exact hM0 (selSum_zero _)
    exact hrankL s h0 (by simpa [hLlen] using hs)
  · set C := Submodule.span (ZMod 2) {y | y ∈ L} with hC
    let f : Fin (2 ^ gens.length) → C := fun s =>
      ⟨selSum L s, selSum_mem (fun x hx => Submodule.subset_span hx) _⟩
    have hf : Function.Bijective f := by
      constructor
      · intro s t hst
        have he : selSum L (s : ℕ) = selSum L t := congrArg Subtype.val hst
        have hx : selSum L ((s : ℕ) ^^^ t) = 0 := by
          rw [selSum_xor, he]
          rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]
        by_contra hst'
        have hne' : (s : ℕ) ^^^ t ≠ 0 := by
          rw [Ne, Nat.xor_eq_zero_iff]
          exact fun h => hst' (Fin.ext h)
        exact hne _ hne' (Nat.xor_lt_two_pow s.isLt t.isLt) hx
      · rintro ⟨M, hM⟩
        obtain ⟨s, hs, hMs⟩ := exists_selSum_of_mem_span hM
        exact ⟨⟨s, by simpa [hLlen] using hs⟩, Subtype.ext hMs.symm⟩
    have hcard := Nat.card_eq_of_bijective f hf
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C), Nat.card_zmod, Nat.card_fin] at hcard
    exact Nat.pow_right_injective le_rfl hcard.symm

end code

/-- Rank at least three for every nonzero selector, from a list of candidate minors. -/
theorem rank_of_minors {m n : ℕ} (gens : List ℕ)
    (minors : List ((Fin m × Fin m × Fin m) × (Fin n × Fin n × Fin n)))
    (h : ∀ s : Fin (2 ^ gens.length), (s : ℕ) ≠ 0 → ∃ t ∈ minors,
      det3B (xorSel gens s) n t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2 = true) :
    ∀ s, s ≠ 0 → s < 2 ^ gens.length → 3 ≤ (toMat m n (xorSel gens s)).rank := by
  intro s h0 hs
  obtain ⟨t, -, ht⟩ := h ⟨s, hs⟩ h0
  exact rank_ge_three_of_det3B _ _ _ _ _ _ ht

/-- The two generators of `E₄` printed in arXiv:2608.08478v2, Remark 8, as row-major codes
(bit `4 * i + j` is the entry in row `i`, column `j`, row `0` on top):
`806` is `[[0,1,1,0],[0,1,0,0],[1,1,0,0]]` and `542` is `[[0,1,1,1],[1,0,0,0],[0,1,0,0]]`. -/
def gensE4 : List ℕ := [806, 542]

/-- The six generators of `E₅` from `.arxiv/2608.08478v2/source/anc/e5_dim6_certificate.json`
(`basis_column_masks`, where bit `r` of a column mask is row `r`, bit `0` the top row):
`[3,2,8,0,0]`, `[0,8,2,1,0]`, `[8,2,0,1,1]`, `[1,2,6,1,0]`, `[3,7,0,0,1]`, `[5,1,3,0,0]`,
re-encoded row-major (bit `5 * i + j` is the entry in row `i`, column `j`). -/
def gensE5 : List ℕ := [131169, 65672, 32856, 4297, 2163, 1159]

/-- Candidate minors for `E₄`: every nonzero codeword has one of them nonzero. -/
def minorsE4 : List ((Fin 3 × Fin 3 × Fin 3) × (Fin 4 × Fin 4 × Fin 4)) :=
  [((0, 1, 2), (0, 1, 2)), ((0, 1, 2), (0, 1, 3))]
/-- Candidate minors for `E₅`: every nonzero codeword has one of them nonzero. -/
def minorsE5 : List ((Fin 4 × Fin 4 × Fin 4) × (Fin 5 × Fin 5 × Fin 5)) :=
  [((0, 1, 2), (0, 1, 2)), ((0, 2, 3), (0, 1, 2)), ((0, 1, 3), (0, 1, 4)), ((0, 1, 3), (0, 2, 3)),
   ((0, 2, 3), (0, 1, 3)), ((0, 1, 2), (1, 2, 4)), ((0, 1, 3), (0, 1, 2)), ((0, 1, 2), (0, 1, 4)),
   ((0, 1, 3), (0, 2, 4)), ((0, 1, 3), (1, 2, 3)), ((0, 2, 3), (1, 2, 4)), ((1, 2, 3), (0, 1, 2))]

theorem gensE4_supp : ∀ g ∈ gensE4, ∀ i : Fin 3, ∀ j : Fin 4,
    diagramE4 j ≤ (i : ℕ) → g.testBit (4 * i + j) = false := by decide
theorem gensE5_supp : ∀ g ∈ gensE5, ∀ i : Fin 4, ∀ j : Fin 5,
    diagramE5 j ≤ (i : ℕ) → g.testBit (5 * i + j) = false := by decide

theorem minorsE4_ok : ∀ s : Fin (2 ^ gensE4.length), (s : ℕ) ≠ 0 → ∃ t ∈ minorsE4,
    det3B (xorSel gensE4 s) 4 t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2 = true := by decide
theorem minorsE5_ok : ∀ s : Fin (2 ^ gensE5.length), (s : ℕ) ≠ 0 → ∃ t ∈ minorsE5,
    det3B (xorSel gensE5 s) 5 t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2 = true := by decide

end Small


theorem exists_code_diagramE4 :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 4) (ZMod 2)),
      (∀ M ∈ C, SupportedOn diagramE4 M) ∧ MinRankAtLeast C 3 ∧
        Module.finrank (ZMod 2) C = 2 :=
  Small.code_of_gens diagramE4 Small.gensE4 Small.gensE4_supp
    (Small.rank_of_minors _ _ Small.minorsE4_ok)

theorem exists_code_diagramE5 :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 5) (ZMod 2)),
      (∀ M ∈ C, SupportedOn diagramE5 M) ∧ MinRankAtLeast C 3 ∧
        Module.finrank (ZMod 2) C = 6 :=
  Small.code_of_gens diagramE5 Small.gensE5 Small.gensE5_supp
    (Small.rank_of_minors _ _ Small.minorsE5_ok)

end CounterexampleEtzion
