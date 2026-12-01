module

public import CounterexampleEtzion.Lemmas.CheckersSpec
public import CounterexampleEtzion.Lemmas.Codes

@[expose] public section

/-!
# Soundness of the good-functional filter

Fix codewords `Xs` of a code whose bottom blocks are the matrices `Ub`. The two tail entries of
`selSum Xs c` are linear in the selector `c`, with masks `tailMask 4 Xs` and `tailMask 5 Xs`.
Each of the three nonzero combinations of these functionals vanishes on none of the planes
of a valid table (arXiv:2608.08478v2, Lemma 5, in the form used here).
-/

namespace CounterexampleEtzion

/-- The mask of the functional `c ↦ (selSum Xs c) 0 j`: bit `a` is entry `(0, j)` of `Xs[a]`. -/
def tailMask (j : Fin 6) : List Mat56 → ℕ
  | [] => 0
  | X :: Xs => (X 0 j).val + 2 * tailMask j Xs

theorem tailMask_lt (j : Fin 6) (Xs : List Mat56) : tailMask j Xs < 2 ^ Xs.length := by
  sorry

/-- Lists of witnesses exist. -/
theorem exists_forall₂_of_forall_mem {α β : Type*} {P : α → β → Prop} {l : List β}
    (h : ∀ b ∈ l, ∃ a, P a b) : ∃ as : List α, List.Forall₂ P as l := by
  sorry

/-- The tail entries of a selected sum of codewords. -/
theorem selSum_tail (j : Fin 6) (Xs : List Mat56) (hlen : Xs.length ≤ 16) (c : ℕ) :
    selSum Xs c 0 j = ((par16 (tailMask j Xs &&& c) : ℕ) : ZMod 2) := by
  sorry

/-- The bottom block of a selected sum of codewords. -/
theorem bottom_selSum {Xs : List Mat56} {Ub : List ℕ}
    (h : List.Forall₂ (fun X u => bottom X = toMat 4 4 u) Xs Ub) (c : ℕ) :
    bottom (selSum Xs c) = toMat 4 4 (xorSel Ub c) := by
  sorry

/-- **Soundness of the filter.** The tail functionals and their sum are good. -/
theorem tails_mem_good {Ub : List ℕ} {V : List VEntry} {G : List ℕ} (hlen : Ub.length = 12)
    (hUb : ∀ u ∈ Ub, u < 2 ^ 16) (hV : V.all (VEntry.ok Ub) = true) (hne : 0 < V.length) (hG : goodUpTo V 4095 = G)
    {C : Submodule (ZMod 2) Mat56} (hC : IsCode C) {Xs : List Mat56}
    (hXs : List.Forall₂ (fun X u => X ∈ C ∧ bottom X = toMat 4 4 u) Xs Ub) :
    tailMask 4 Xs ∈ G ∧ tailMask 5 Xs ∈ G ∧ tailMask 4 Xs ^^^ tailMask 5 Xs ∈ G := by
  sorry

theorem noPair_false {G : List ℕ} (h : noPair G = true) {p q : ℕ} (hp : p ∈ G) (hq : q ∈ G)
    (hpq : p ^^^ q ∈ G) : False := by
  sorry

/-- A member of the first list of a pointwise check has a partner. -/
theorem exists_of_allZip {α β : Type} {f : α → β → Bool} {l₁ : List α} {l₂ : List β}
    (h : allZip f l₁ l₂ = true) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, f a b = true := by
  sorry

theorem mem_validPairs {G : List ℕ} {p q : ℕ} (hp : p ∈ G) (hq : q ∈ G) (hpq : p ^^^ q ∈ G) :
    (p, q) ∈ validPairs G := by
  sorry

/-- **Soundness of a transport certificate.** The code contains, for every matrix `k` of the
kernel representative, a codeword with bottom block `A * k * B` and zero tail. -/
theorem trOk_sound {Ub : List ℕ} {Kb : ℕ → List ℕ} {t : ℕ × ℕ × ℕ × List ℕ}
    {C : Submodule (ZMod 2) Mat56} {Xs : List Mat56} (hlen : Ub.length = 12)
    (hXs : List.Forall₂ (fun X u => X ∈ C ∧ bottom X = toMat 4 4 u) Xs Ub)
    (h : trOk Ub Kb (tailMask 4 Xs, tailMask 5 Xs) t = true) :
    isInv t.2.1 = true ∧ isInv t.2.2.1 = true ∧
      ∀ k ∈ Kb t.1, ∃ X ∈ C, bottom X = toMat 4 4 (mm (mm t.2.1 k) t.2.2.1) ∧
        X 0 4 = 0 ∧ X 0 5 = 0 := by
  sorry

end CounterexampleEtzion
