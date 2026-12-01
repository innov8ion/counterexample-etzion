module

public import CounterexampleEtzion

@[expose] public section

/-!
# Proved solution

Comparator checks that each declaration below has exactly the same statement as its counterpart
in `Challenge.lean` and uses only the permitted axioms.
-/

namespace CounterexampleEtzion

/-!
### Matching the statement of `Challenge.lean` exactly

`Challenge.lean` imports four Mathlib modules. There, in `Module.finrank (ZMod 2) C`, Lean finds
the `ZMod 2`-module structure on a submodule `C` through `AddSubgroupClass.instZModModule`.
With all of Mathlib imported, as here, it finds the same structure through `Submodule.module`.
Comparator requires identical terms, so the notation `dimF2 C` below spells out the term that
`Module.finrank (ZMod 2) C` elaborates to in `Challenge.lean`. The two module structures are
definitionally equal, so the proofs from `Basic.lean` apply unchanged, and
`scripts/check-statements.sh` confirms that the statements agree with `Challenge.lean`.
-/

local notation "F2sr" => (@CommSemiring.toSemiring (ZMod 2) (@Semifield.toCommSemiring (ZMod 2)
  (@Field.toSemifield (ZMod 2) (@ZMod.instField 2 Nat.fact_prime_two))))
local notation "F2sr'" => (@CommSemiring.toSemiring (ZMod 2)
  (@CommRing.toCommSemiring (ZMod 2) (ZMod.commRing 2)))
local notation "F2ring" => (@DivisionRing.toRing (ZMod 2)
  (@Field.toDivisionRing (ZMod 2) (@ZMod.instField 2 Nat.fact_prime_two)))
local notation "M56" => Matrix (Fin 5) (Fin 6) (ZMod 2)
local notation "M56acm" => (@Matrix.addCommMonoid (Fin 5) (Fin 6) (ZMod 2)
  (@Semiring.toAddCommMonoid (ZMod 2) F2sr))
local notation "M56acg" => (@Matrix.addCommGroup (Fin 5) (Fin 6) (ZMod 2)
  (@Ring.toAddCommGroup (ZMod 2) F2ring))
local notation "M56mod" => (@Matrix.module (Fin 5) (Fin 6) (ZMod 2) (ZMod 2) F2sr
  (@Semiring.toAddCommMonoid (ZMod 2) F2sr) (@Semiring.toModule (ZMod 2) F2sr))
local notation "M56mod'" => (@Matrix.module (Fin 5) (Fin 6) (ZMod 2) (ZMod 2) F2sr'
  (@Semiring.toAddCommMonoid (ZMod 2) F2sr) (@Semiring.toModule (ZMod 2) F2sr'))
local notation "dimF2 " C:max => @Module.finrank (ZMod 2) (↥C) F2sr
  (@Submodule.addCommMonoid (ZMod 2) M56 F2sr M56acm M56mod C)
  (@AddSubgroupClass.instZModModule 2 (@Submodule (ZMod 2) M56 F2sr M56acm M56mod) M56 M56acg
    (@Submodule.setLike (ZMod 2) M56 F2sr M56acm M56mod)
    (@Submodule.addSubgroupClass (ZMod 2) M56 F2ring M56acg M56mod) C M56mod')

/-- **arXiv:2608.08478v2, Theorem 1 and its Corollary.** For the Ferrers diagram
`E = (5, 5, 5, 5, 1, 1)` and minimum rank distance `3` over `𝔽₂`: `E` is a Ferrers diagram,
its Etzion–Silberstein bound is `12`, some binary linear code supported on `E` with minimum
rank distance at least `3` has dimension `11`, and every such code has dimension at most `11`.
So the largest such dimension is `11`, below the bound. Here `dimF2 C` is
`Module.finrank (ZMod 2) C`, as explained above. -/
theorem main_result :
    IsFerrersDiagram 5 diagramE ∧ esBound diagramE 3 = 12 ∧
    (∃ C : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 6) (ZMod 2)),
      (∀ M ∈ C, SupportedOn diagramE M) ∧ MinRankAtLeast C 3 ∧ dimF2 C = 11) ∧
    (∀ C : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 6) (ZMod 2)),
      (∀ M ∈ C, SupportedOn diagramE M) → MinRankAtLeast C 3 → dimF2 C ≤ 11) :=
  ⟨isFerrersDiagram_diagramE, esBound_diagramE, lower_bound, upper_bound⟩

/-- **arXiv:2608.08478v2, Corollary (Section 6).** The Etzion–Silberstein conjecture is false. -/
theorem etzionSilberstein_false : ¬ EtzionSilbersteinConjecture :=
  not_etzionSilbersteinConjecture

end CounterexampleEtzion
