module

public import Mathlib
public import CounterexampleEtzion.Defs
public import CounterexampleEtzion.Lemmas.CheckersSpec
public import CounterexampleEtzion.Lemmas.RankCheck

@[expose] public section

/-!
# Soundness of the exact-rank checker

`rankOk x m n S` certifies that the matrix `toMat m n x` has rank `|S|`; `ranksOf` runs it over
the codewords `xorSel gens k` of a code; and from a full run over all `2 ^ gens.length`
selectors, with the zero codeword the only one of rank `0`, the code spanned by the generators
has dimension `gens.length` and rank counts given by the certified ranks.
-/

namespace CounterexampleEtzion

/-- A certificate accepted by `rankOk` gives the exact rank. -/
theorem rank_toMat_of_rankOk {x m n S : ℕ} (h : rankOk x m n S = true) :
    (toMat m n x).rank = (selRows (rowsOf x m n) S).length := by
  sorry

/-- `ranksOf` over a concatenation of certificate lists. -/
theorem ranksOf_append (gens : List ℕ) (m n k : ℕ) (c₁ c₂ : List ℕ) :
    ranksOf gens m n k (c₁ ++ c₂) =
      (ranksOf gens m n k c₁).bind fun l₁ =>
        (ranksOf gens m n (k + c₁.length) c₂).map fun l₂ => l₁ ++ l₂ := by
  sorry

/-- From a full run of the checker: the span of the generators has dimension `gens.length`, and
it has `l.count k` members of rank `k`, for every `k`. -/
theorem span_of_ranksOf {m n : ℕ} (gens cert l : List ℕ)
    (hlen : cert.length = 2 ^ gens.length) (h : ranksOf gens m n 0 cert = some l)
    (h0 : l.count 0 = 1) :
    Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range fun i : Fin gens.length => toMat m n gens[i])) =
      gens.length ∧
    ∀ k, rankCount
        (Submodule.span (ZMod 2) (Set.range fun i : Fin gens.length => toMat m n gens[i])) k =
      l.count k := by
  sorry

end CounterexampleEtzion
