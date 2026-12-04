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
  sorry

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
  sorry

end CounterexampleEtzion
