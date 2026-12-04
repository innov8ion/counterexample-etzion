module

public import CounterexampleEtzion.Lemmas.RankFacts

@[expose] public section

/-!
# Puncturing and inclusion (Couvée–Neri, Theorem 7.5, one direction)

From a code of `(k+1) × k` matrices whose puncturing on one row lies in a larger code of `k × k`
matrices, a code on a diagram with `b` one-cell columns is glued, as in the proof of Theorem 7.5
of arXiv:2604.27868v1. With `k = 4`, `b = 2` and distance `3` the diagram is `E`, so the upper
bound of arXiv:2608.08478v2, Theorem 1 rules the pair out.
-/

namespace CounterexampleEtzion

open Module

/-- General block-rank lemma: if the last `b` columns vanish below the top row and the top row
is nonzero somewhere in them, the rank is at least one more than that of the lower-left block. -/
theorem rank_dropTop_add_one_le {F : Type*} [Field F] {m n b : ℕ}
    (N : Matrix (Fin (m + 1)) (Fin (n + b)) F)
    (hN : ∀ (i : Fin m) (j : Fin b), N i.succ (Fin.natAdd n j) = 0)
    (j0 : Fin b) (h0 : N 0 (Fin.natAdd n j0) ≠ 0) :
    (dropTop N).rank + 1 ≤ N.rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  set S := Submodule.span F (Set.range (dropTop N).row)
  have hfin : Module.finrank F (S.map (appendZeroLin F n b)) = Module.finrank F S :=
    (Submodule.equivMapOfInjective _ appendZeroLin_injective S).finrank_eq.symm
  rw [← hfin, Nat.add_one_le_iff]
  apply Submodule.finrank_lt_finrank_of_lt
  rw [lt_iff_le_and_ne]
  constructor
  · rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨k.succ, ?_⟩
    funext j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp [appendZeroLin_apply, dropTop, Matrix.row]
    · simp [appendZeroLin_apply, Matrix.row, hN]
  · intro heq
    have hmem : N 0 ∈ S.map (appendZeroLin F n b) := by
      rw [heq]; exact Submodule.subset_span ⟨0, rfl⟩
    obtain ⟨x, -, hx⟩ := hmem
    have := congr_fun hx (Fin.natAdd n j0)
    simp [appendZeroLin_apply] at this
    exact h0 this.symm

/-- Puncturing on row `r`: delete that row. -/
def punctureLin (F : Type*) [Field F] {k l : ℕ} (r : Fin (k + 1)) :
    Matrix (Fin (k + 1)) (Fin l) F →ₗ[F] Matrix (Fin k) (Fin l) F where
  toFun M := M.submatrix r.succAbove id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem punctureLin_apply {F : Type*} [Field F] {k l : ℕ} (r : Fin (k + 1))
    (M : Matrix (Fin (k + 1)) (Fin l) F) (i : Fin k) (j : Fin l) :
    punctureLin F r M i j = M (r.succAbove i) j := rfl

theorem eq_zero_of_row_and_puncture {F : Type*} [Field F] {k l : ℕ} (r : Fin (k + 1))
    (M : Matrix (Fin (k + 1)) (Fin l) F) (hr : M r = 0) (hp : punctureLin F r M = 0) : M = 0 := by
  ext i j
  rcases eq_or_ne i r with rfl | hi
  · simpa using congr_fun hr j
  · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
    exact congr_fun (congr_fun hp i') j

/-- The glue map: `(M, a) ↦` the matrix with top row `(M r, a)` and, below it, `(punct M + g a, 0)`. -/
def glue {F : Type*} [Field F] {k b : ℕ} (r : Fin (k + 1))
    (g : (Fin b → F) →ₗ[F] Matrix (Fin k) (Fin k) F) :
    (Matrix (Fin (k + 1)) (Fin k) F × (Fin b → F)) →ₗ[F] Matrix (Fin (k + 1)) (Fin (k + b)) F where
  toFun p := Matrix.of fun i j =>
    Fin.cases (motive := fun _ => F) (Fin.append (p.1 r) p.2 j)
      (fun i' => Fin.append ((punctureLin F r p.1 + g p.2) i') (fun _ : Fin b => (0 : F)) j) i
  map_add' p q := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;>
      simp [add_add_add_comm]
  map_smul' c p := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;>
      simp [mul_add]

variable {F : Type*} [Field F] {k b : ℕ} (r : Fin (k + 1))
  (g : (Fin b → F) →ₗ[F] Matrix (Fin k) (Fin k) F)

theorem glue_top_right (M : Matrix (Fin (k + 1)) (Fin k) F) (a : Fin b → F) (l : Fin b) :
    glue r g (M, a) 0 (Fin.natAdd k l) = a l := by
  simp [glue]

theorem glue_top_left (M : Matrix (Fin (k + 1)) (Fin k) F) (a : Fin b → F) (l : Fin k) :
    glue r g (M, a) 0 (Fin.castAdd b l) = M r l := by
  simp [glue]

theorem glue_low_right (M : Matrix (Fin (k + 1)) (Fin k) F) (a : Fin b → F) (i : Fin k)
    (l : Fin b) : glue r g (M, a) i.succ (Fin.natAdd k l) = 0 := by
  simp [glue]

theorem dropTop_glue (M : Matrix (Fin (k + 1)) (Fin k) F) (a : Fin b → F) :
    dropTop (glue r g (M, a)) = punctureLin F r M + g a := by
  ext i j
  simp [dropTop, glue]

theorem glue_injective : Function.Injective (glue r g) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨M, a⟩ h
  have ha : a = 0 := by
    funext l
    have := congr_fun (congr_fun h 0) (Fin.natAdd k l)
    simpa [glue_top_right] using this
  subst ha
  have hr : M r = 0 := by
    funext l
    have := congr_fun (congr_fun h 0) (Fin.castAdd b l)
    simpa [glue_top_left] using this
  have hp : punctureLin F r M = 0 := by
    have := congr_arg dropTop h
    rw [dropTop_glue, map_zero, add_zero] at this
    rw [this]; rfl
  rw [eq_zero_of_row_and_puncture r M hr hp]
  rfl

/-- With `a = 0`, the first `k` columns of the glued matrix are `M` with row `r` moved to the top. -/
theorem rank_le_rank_glue_zero (M : Matrix (Fin (k + 1)) (Fin k) F) :
    M.rank ≤ (glue r g (M, 0)).rank := by
  have h : (glue r g (M, 0)).submatrix id (Fin.castAdd b) =
      M.submatrix r.cycleRange.symm (Equiv.refl _) := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [glue]
    · simp [glue]
  have h2 := Matrix.rank_submatrix M r.cycleRange.symm (Equiv.refl (Fin k))
  rw [← h2, ← h]
  exact Matrix.rank_submatrix_le _ _ _

/-- **Gluing** (arXiv:2604.27868v1, proof of Theorem 7.5, the direction from the conjecture to a
code on the diagram), over any field. From a code `C₁` of `(k+1) × k` matrices with minimum rank
distance at least `d + 1` whose puncturing on row `r` lies in a code `C₂` of `k × k` matrices with
minimum rank distance at least `d` and `b` more dimensions, there is a code of `(k+1) × (k+b)`
matrices of dimension `dim C₁ + b` and minimum rank distance at least `d + 1` whose last `b`
columns vanish below the top row. -/
theorem exists_glued_code {F : Type*} [Field F] {k b d : ℕ} (hd : 1 ≤ d)
    (C₁ : Submodule F (Matrix (Fin (k + 1)) (Fin k) F))
    (C₂ : Submodule F (Matrix (Fin k) (Fin k) F)) (r : Fin (k + 1))
    (h₁ : MinRankAtLeast C₁ (d + 1)) (h₂ : MinRankAtLeast C₂ d)
    (hsub : ∀ M ∈ C₁, M.submatrix r.succAbove id ∈ C₂)
    (hdim : finrank F C₂ = finrank F C₁ + b) :
    ∃ D : Submodule F (Matrix (Fin (k + 1)) (Fin (k + b)) F),
      finrank F D = finrank F C₁ + b ∧ MinRankAtLeast D (d + 1) ∧
      ∀ N ∈ D, ∀ (i : Fin k) (l : Fin b), N i.succ (Fin.natAdd k l) = 0 := by
  set P := punctureLin F (l := k) r with hP
  -- puncturing is injective on `C₁`
  have hPinj : ∀ M ∈ C₁, P M = 0 → M = 0 := by
    intro M hM h0
    by_contra hne
    have h3 := h₁ M hM hne
    have h1 : M.rank ≤ ({r} : Finset (Fin (k + 1))).card := by
      refine rank_le_card_of_rows M {r} fun i hi j => ?_
      have hi' : i ≠ r := by simpa using hi
      obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi'
      exact congr_fun (congr_fun h0 i') j
    simp at h1
    omega
  set C₁' := C₁.map P with hC₁'
  have hle : C₁' ≤ C₂ := by
    rintro _ ⟨M, hM, rfl⟩
    exact hsub M hM
  have hd₁' : finrank F C₁' = finrank F C₁ := by
    have hinj : Function.Injective (P ∘ₗ C₁.subtype) :=
      (injective_iff_map_eq_zero (P ∘ₗ C₁.subtype)).mpr fun x hx =>
        Subtype.ext (hPinj x.1 x.2 hx)
    have := LinearMap.finrank_range_of_inj hinj
    rw [LinearMap.range_comp, Submodule.range_subtype] at this
    rw [hC₁', this]
  -- a complement `W` of `C₁'` inside `C₂`
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl C₁'
  set W := q ⊓ C₂ with hW
  have hdisj : C₁' ⊓ W = ⊥ := by
    rw [hW, ← inf_assoc, hq.inf_eq_bot, bot_inf_eq]
  have hsup : C₁' ⊔ W = C₂ := by
    rw [hW, ← sup_inf_assoc_of_le q hle, hq.sup_eq_top, top_inf_eq]
  have hdW : finrank F W = b := by
    have := Submodule.finrank_sup_add_finrank_inf_eq C₁' W
    rw [hsup, hdisj, finrank_bot, hdim, hd₁'] at this
    omega
  let bW := Module.finBasisOfFinrankEq F W hdW
  let g : (Fin b → F) →ₗ[F] Matrix (Fin k) (Fin k) F :=
    W.subtype ∘ₗ bW.equivFun.symm.toLinearMap
  have hgW : ∀ a, g a ∈ W := fun a => (bW.equivFun.symm a).2
  have hg0 : ∀ a, g a = 0 → a = 0 := by
    intro a ha
    have : bW.equivFun.symm a = 0 := Subtype.ext ha
    exact (LinearEquiv.map_eq_zero_iff _).mp this
  -- the glued code
  let T := glue (F := F) r g
  refine ⟨(C₁.prod ⊤).map T, ?_, ?_, ?_⟩
  · have e := (Submodule.equivMapOfInjective T (glue_injective r g) (C₁.prod ⊤)).finrank_eq
    have e2 := (Submodule.prodEquiv C₁ (⊤ : Submodule F (Fin b → F))).finrank_eq
    rw [Module.finrank_prod, finrank_top, Module.finrank_fin_fun] at e2
    exact e.symm.trans e2
  · rintro _ ⟨⟨M, a⟩, ⟨hM, -⟩, rfl⟩ hne
    have hM : M ∈ C₁ := hM
    by_cases ha : a = 0
    · subst ha
      have hM0 : M ≠ 0 := by
        rintro rfl
        exact hne (map_zero T)
      exact (h₁ M hM hM0).trans (rank_le_rank_glue_zero r g M)
    · obtain ⟨l, hl⟩ := Function.ne_iff.mp ha
      have hX : P M + g a ∈ C₂ :=
        C₂.add_mem (hle ⟨M, hM, rfl⟩) (hgW a).2
      have hX0 : P M + g a ≠ 0 := by
        intro h0
        have hmem : g a ∈ C₁' ⊓ W := by
          refine ⟨?_, hgW a⟩
          have : g a = P (-M) := by
            rw [map_neg]; exact (neg_eq_of_add_eq_zero_right h0).symm
          rw [this]
          exact ⟨-M, C₁.neg_mem hM, rfl⟩
        rw [hdisj] at hmem
        exact ha (hg0 a ((Submodule.mem_bot _).mp hmem))
      have h2 := h₂ _ hX hX0
      have h3 := rank_dropTop_add_one_le (T (M, a)) (glue_low_right r g M a) l
        (by rw [glue_top_right]; exact hl)
      rw [dropTop_glue] at h3
      exact (Nat.add_le_add_right h2 1).trans h3
  · rintro _ ⟨⟨M, a⟩, -, rfl⟩ i l
    exact glue_low_right r g M a i l

/-- The `(5, 3, 𝔽₂)` instance: a pair as in Conjecture 7.4 of arXiv:2604.27868v1 would give a
binary code of dimension `12` supported on `E` with minimum rank distance at least `3`, which
the upper bound `hub` (proved in `Basic.lean`) excludes. -/
theorem no_puncturing_pair
    (hub : ∀ D : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 6) (ZMod 2)),
      (∀ M ∈ D, SupportedOn diagramE M) → MinRankAtLeast D 3 → finrank (ZMod 2) D ≤ 11) :
    ¬ ∃ (C₁ : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 4) (ZMod 2)))
        (C₂ : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))) (r : Fin 5),
      MinRankAtLeast C₁ 3 ∧ finrank (ZMod 2) C₁ = 10 ∧
      MinRankAtLeast C₂ 2 ∧ finrank (ZMod 2) C₂ = 12 ∧
      ∀ M ∈ C₁, M.submatrix r.succAbove id ∈ C₂ := by
  rintro ⟨C₁, C₂, r, h₁, hd₁, h₂, hd₂, hsub⟩
  obtain ⟨D, hdD, hrankD, hzero⟩ := exists_glued_code (F := ZMod 2) (k := 4) (b := 2) (d := 2)
    (by norm_num) C₁ C₂ r h₁ h₂ hsub (by rw [hd₁, hd₂])
  have hsuppD : ∀ N ∈ D, SupportedOn diagramE N := by
    intro N hN i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro hij; fin_cases j <;> simp [diagramE] at hij
    · refine Fin.addCases (m := 4) (n := 2) (fun l => ?_) (fun l => ?_) j
      · intro hij
        exfalso
        have : diagramE (Fin.castAdd 2 l) = 5 := by fin_cases l <;> rfl
        rw [this] at hij
        have := i'.succ.isLt
        omega
      · intro _; exact hzero N hN i' l
  have h := hub D hsuppD hrankD
  have e : finrank (ZMod 2) D = 10 + 2 := hdD.trans (congrArg (· + 2) hd₁)
  exact absurd ((Nat.le_of_eq e.symm).trans h) (by norm_num)

end CounterexampleEtzion
