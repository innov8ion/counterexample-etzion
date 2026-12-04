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

/- The same term as `dimF2`, for `m × n` matrices: the dimension of a binary code of `m × n`
matrices, written as `Module.finrank (ZMod 2) C` elaborates in `Challenge.lean`. -/
local notation "MF2 " m:max n:max => Matrix (Fin m) (Fin n) (ZMod 2)
local notation "dimF2mn " m:max n:max C:max => @Module.finrank (ZMod 2) (↥C) F2sr
  (@Submodule.addCommMonoid (ZMod 2) (MF2 m n) F2sr
    (@Matrix.addCommMonoid (Fin m) (Fin n) (ZMod 2) (@Semiring.toAddCommMonoid (ZMod 2) F2sr))
    (@Matrix.module (Fin m) (Fin n) (ZMod 2) (ZMod 2) F2sr
      (@Semiring.toAddCommMonoid (ZMod 2) F2sr) (@Semiring.toModule (ZMod 2) F2sr)) C)
  (@AddSubgroupClass.instZModModule 2
    (@Submodule (ZMod 2) (MF2 m n) F2sr
      (@Matrix.addCommMonoid (Fin m) (Fin n) (ZMod 2) (@Semiring.toAddCommMonoid (ZMod 2) F2sr))
      (@Matrix.module (Fin m) (Fin n) (ZMod 2) (ZMod 2) F2sr
        (@Semiring.toAddCommMonoid (ZMod 2) F2sr) (@Semiring.toModule (ZMod 2) F2sr)))
    (MF2 m n) (@Matrix.addCommGroup (Fin m) (Fin n) (ZMod 2) (@Ring.toAddCommGroup (ZMod 2) F2ring))
    (@Submodule.setLike (ZMod 2) (MF2 m n) F2sr
      (@Matrix.addCommMonoid (Fin m) (Fin n) (ZMod 2) (@Semiring.toAddCommMonoid (ZMod 2) F2sr))
      (@Matrix.module (Fin m) (Fin n) (ZMod 2) (ZMod 2) F2sr
        (@Semiring.toAddCommMonoid (ZMod 2) F2sr) (@Semiring.toModule (ZMod 2) F2sr)))
    (@Submodule.addSubgroupClass (ZMod 2) (MF2 m n) F2ring
      (@Matrix.addCommGroup (Fin m) (Fin n) (ZMod 2) (@Ring.toAddCommGroup (ZMod 2) F2ring))
      (@Matrix.module (Fin m) (Fin n) (ZMod 2) (ZMod 2) F2sr
        (@Semiring.toAddCommMonoid (ZMod 2) F2sr) (@Semiring.toModule (ZMod 2) F2sr))) C
    (@Matrix.module (Fin m) (Fin n) (ZMod 2) (ZMod 2) F2sr'
      (@Semiring.toAddCommMonoid (ZMod 2) F2sr) (@Semiring.toModule (ZMod 2) F2sr')))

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

/-- **The Etzion–Silberstein bound** [Etzion–Silberstein 2009, Theorem 1], used in
arXiv:2608.08478v2, Section 2 and in the proof of Proposition 9. Over any field, for any
column heights `c` and any `d ≥ 1`, a linear code of `m × n` matrices supported on `c` with
minimum rank distance at least `d` has dimension at most `esBound c d`. (Stated for all column
heights; the paper states it for Ferrers diagrams, a special case.) -/
theorem finrank_le_esBound (F : Type*) [Field F] {m n : ℕ} (c : Fin n → ℕ) {d : ℕ}
    (hd : 1 ≤ d) (C : Submodule F (Matrix (Fin m) (Fin n) F))
    (hsupp : ∀ M ∈ C, SupportedOn c M) (hrank : MinRankAtLeast C d) :
    Module.finrank F C ≤ esBound c d :=
  es_bound F c hd C hsupp hrank

/-- **arXiv:2608.08478v2, Proposition 9 (row-cone propagation), the bound.** With
`b = ν_min(𝒟, d) > 0` and `d ≥ 1`, the row cone `𝖱(𝒟)` has `ν_min(𝖱(𝒟), d + 1) = b`.
(Stated for all column heights; the paper assumes a nonempty Ferrers diagram.) -/
theorem rowCone_esBound {n : ℕ} (c : Fin n → ℕ) (d b : ℕ) (hd : 1 ≤ d)
    (hb : b = esBound c d) (hb0 : 0 < b) :
    esBound (rowCone c b) (d + 1) = b :=
  rowCone_bound c d b hd hb hb0

/-- **arXiv:2608.08478v2, Proposition 9 (row-cone propagation), the optimum.** Over any field
`F`, with `b = ν_min(𝒟, d) > 0` and `d ≥ 1`: for every `a`, `κ_F(𝖱(𝒟), d + 1) = a` if and
only if `κ_F(𝒟, d) = a`, where the row cone has one row more than the `m` rows of `𝒟`.
(Stated for all column heights; the paper assumes a nonempty Ferrers diagram.) -/
theorem rowCone_isGreatest_iff (F : Type*) [Field F] (m : ℕ) {n : ℕ} (c : Fin n → ℕ)
    (d b : ℕ) (hd : 1 ≤ d) (hb : b = esBound c d) (hb0 : 0 < b) (a : ℕ) :
    IsGreatest (codeDimensions F (m + 1) (rowCone c b) (d + 1)) a ↔
      IsGreatest (codeDimensions F m c d) a :=
  rowCone_optimum F m c d b hd hb hb0 a

/-- **arXiv:2608.08478v2, Corollary 10.** For every `t ≥ 0`, `𝓔_t` is a Ferrers diagram with
`t + 5` rows, `ν_min(𝓔_t, t + 3) = 12`, and `κ_{𝔽₂}(𝓔_t, t + 3) = 11`. -/
theorem diagramFamily_result (t : ℕ) :
    IsFerrersDiagram (t + 5) (diagramFamily t) ∧ esBound (diagramFamily t) (t + 3) = 12 ∧
      IsGreatest (codeDimensions (ZMod 2) (t + 5) (diagramFamily t) (t + 3)) 11 :=
  family_result t

/-- **arXiv:2608.08478v2, Corollary 10, the transposed diagrams** (and, at `t = 0`, Remark 7:
the transposed diagram `(6, 4, 4, 4, 4)` of `E`). For every `t ≥ 0`, the transpose of `𝓔_t` is
a Ferrers diagram with `6 + 12 t` rows, its bound at distance `t + 3` is `12`, and its binary
optimum at that distance is `11`. -/
theorem conjugate_diagramFamily_result (t : ℕ) :
    IsFerrersDiagram (6 + 12 * t) (conjugateDiagram (t + 5) (diagramFamily t)) ∧
      esBound (conjugateDiagram (t + 5) (diagramFamily t)) (t + 3) = 12 ∧
      IsGreatest (codeDimensions (ZMod 2) (6 + 12 * t)
        (conjugateDiagram (t + 5) (diagramFamily t)) (t + 3)) 11 :=
  conjugate_family_result t

/-- **arXiv:2608.08478v2, Corollary 11, first sentence.** For every minimum rank distance
`d ≥ 3` there is a Ferrers diagram for which the Etzion–Silberstein bound is not attained over
`𝔽₂`: every binary linear code supported on it with minimum rank distance at least `d` has
dimension below the bound. (The corollary's second sentence, on irreducible pairs, is
`esBound_not_attained_irreducible` below.) -/
theorem esBound_not_attained_every_distance (d : ℕ) (hd : 3 ≤ d) :
    ∃ (m n : ℕ) (c : Fin n → ℕ), IsFerrersDiagram m c ∧
      ∀ k ∈ codeDimensions (ZMod 2) m c d, k < esBound c d :=
  not_attained_every_distance d hd

/-- **arXiv:2608.08478v2, Remark 8.** The two smaller diagrams of the family attain their
bounds over `𝔽₂` at distance `3`: both are Ferrers diagrams, `ν_min(E₄, 3) = 2 = κ_{𝔽₂}(E₄, 3)` and
`ν_min(E₅, 3) = 6 = κ_{𝔽₂}(E₅, 3)`. -/
theorem smaller_diagrams_attain :
    IsFerrersDiagram 3 diagramE4 ∧ IsFerrersDiagram 4 diagramE5 ∧
    esBound diagramE4 3 = 2 ∧ IsGreatest (codeDimensions (ZMod 2) 3 diagramE4 3) 2 ∧
    esBound diagramE5 3 = 6 ∧ IsGreatest (codeDimensions (ZMod 2) 4 diagramE5 3) 6 :=
  smaller_attain

/-- **arXiv:2608.08478v2, Section 6, the rank distribution `0^1 3^605 4^1098 5^344`.** The code
`codeE` is supported on `E`, has dimension `11`, and has `1`, `605`, `1098` and `344` members of
rank `0`, `3`, `4` and `5`. These add up to `2^11`, so no other rank occurs. -/
theorem codeE_rank_distribution :
    (∀ M ∈ codeE, SupportedOn diagramE M) ∧ dimF2mn 5 6 codeE = 11 ∧
      rankCount codeE 0 = 1 ∧ rankCount codeE 3 = 605 ∧ rankCount codeE 4 = 1098 ∧
      rankCount codeE 5 = 344 :=
  rank_distribution_codeE

/-- **arXiv:2608.08478v2, after Corollary 10, the rank distribution
`0^1 (3+t)^605 (4+t)^1098 (5+t)^344`.** For every `t ≥ 0`, the code `codeFamily t` is supported
on `𝓔_t`, has dimension `11`, and has `1`, `605`, `1098` and `344` members of rank `0`, `t + 3`,
`t + 4` and `t + 5`. These add up to `2^11`, so no other rank occurs. -/
theorem codeFamily_rank_distribution (t : ℕ) :
    (∀ M ∈ codeFamily t, SupportedOn (diagramFamily t) M) ∧
      dimF2mn (t + 5) (6 + 12 * t) (codeFamily t) = 11 ∧
      rankCount (codeFamily t) 0 = 1 ∧ rankCount (codeFamily t) (t + 3) = 605 ∧
      rankCount (codeFamily t) (t + 4) = 1098 ∧ rankCount (codeFamily t) (t + 5) = 344 :=
  rank_distribution_codeFamily t

/-- **arXiv:2608.08478v2, Remark 8, the rank distribution `0^1 3^57 4^6`.** The code `codeE5`
is supported on `E₅`, has dimension `6`, and has `1`, `57` and `6` members of rank `0`, `3` and
`4`. These add up to `2^6`, so no other rank occurs. -/
theorem codeE5_rank_distribution :
    (∀ M ∈ codeE5, SupportedOn diagramE5 M) ∧ dimF2mn 4 5 codeE5 = 6 ∧
      rankCount codeE5 0 = 1 ∧ rankCount codeE5 3 = 57 ∧ rankCount codeE5 4 = 6 :=
  rank_distribution_codeE5

/-- **arXiv:2608.08478v2, Section 6, after the Corollary: the `(n, d, 𝔽) = (5, 3, 𝔽₂)` instance of
the puncturing–inclusion MRD conjecture fails.** Conjecture 7.4 of Couvée and Neri
(arXiv:2604.27868v1) says: for `1 < d < n` and a finite field `𝔽` there is an
`[n × (n-1), n(n-d), d]` MRD code whose puncturing on one row is contained in an
`[(n-1) × (n-1), (n-1)(n-d+1), d-1]` MRD code. For `n = 5` and `d = 3` that is a code of `5 × 4`
matrices of dimension `5 · 2 = 10` and minimum rank distance `3`, and a code of `4 × 4` matrices
of dimension `4 · 3 = 12` and minimum rank distance `2`. No such pair exists over `𝔽₂`, whichever
row `r` is punctured: `M.submatrix r.succAbove id` is `M` with row `r` deleted. The minimum rank
distances are asked to be at least `3` and `2`, not exactly; that admits more pairs, so it makes
the negation stronger. Here
`dimF2mn m n C` is `Module.finrank (ZMod 2) C`, as explained above. -/
theorem puncturingInclusion_instance_false :
    ¬ ∃ (C₁ : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 4) (ZMod 2)))
        (C₂ : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))) (r : Fin 5),
      MinRankAtLeast C₁ 3 ∧ dimF2mn 5 4 C₁ = 10 ∧
      MinRankAtLeast C₂ 2 ∧ dimF2mn 4 4 C₂ = 12 ∧
      ∀ M ∈ C₁, M.submatrix r.succAbove id ∈ C₂ :=
  puncturing_inclusion_instance_false

/-- **arXiv:2608.08478v2, Corollary 11, second sentence.** For every minimum rank distance
`d ≥ 3` there is an irreducible Ferrers-diagram pair for which the Etzion–Silberstein bound is
not attained over `𝔽₂`: a Ferrers diagram `c` such that `(c, d)` is not reducible and every binary
linear code supported on `c` with minimum rank distance at least `d` has dimension below the
bound. The diagram is not named: this states existence, as the corollary does. The proof does not
follow the paper's citation of Couvée and Neri's Corollary 3.13; see `formalization.yaml`. -/
theorem esBound_not_attained_irreducible (d : ℕ) (hd : 3 ≤ d) :
    ∃ (m n : ℕ) (c : Fin n → ℕ), IsFerrersDiagram m c ∧ ¬ IsReducible c d ∧
      ∀ k ∈ codeDimensions (ZMod 2) m c d, k < esBound c d :=
  not_attained_irreducible d hd

/-- **arXiv:2608.08478v2, Introduction ("the irreducible diagram `E_6`") and Remark 8 ("the
irreducible family `E_n`").** The family `diagramEn` contains the paper's three diagrams
`E_4 = (3, 3, 1, 1)`, `E_5 = (4, 4, 4, 1, 1)` and `E_6 = E = (5, 5, 5, 5, 1, 1)`, and for every
`n ≥ 4` the diagram `E_n` is a Ferrers diagram with `n - 1` rows such that the pair `(E_n, 3)` is
not reducible. This is the part of Couvée and Neri's classification at `d = 3`
(arXiv:2604.27868v1, Theorem 6.1) that says the pairs `(E_n, 3)`, `n ≥ 4`, are irreducible. The
classification is not formalized: the proof here is direct from `IsReducible`. -/
theorem diagramEn_irreducible :
    diagramEn 4 = diagramE4 ∧ diagramEn 5 = diagramE5 ∧ diagramEn 6 = diagramE ∧
    ∀ n, 4 ≤ n → IsFerrersDiagram (n - 1) (diagramEn n) ∧ ¬ IsReducible (diagramEn n) 3 :=
  irreducible_family

/-- **arXiv:2608.08478v2, Remark 7 ("the irreducible pair `(F_6, 3)`").** The transposed diagram
`F_6 = Eᵀ` has column heights `(6, 4, 4, 4, 4)`, it is a Ferrers diagram with `6` rows, and the
pair `(F_6, 3)` is not reducible. In Couvée and Neri's classification at `d = 3`
(arXiv:2604.27868v1, Theorem 6.1) this is the member `n = 6` of the family `F_n` of transposes of
the `E_n`, written there with a last column of height `0`. The classification is not formalized:
the proof here is direct from `IsReducible`. Of the family `F_n`, only `n = 6` is stated. -/
theorem conjugate_diagramE_irreducible :
    conjugateDiagram 5 diagramE = ![6, 4, 4, 4, 4] ∧
    IsFerrersDiagram 6 (conjugateDiagram 5 diagramE) ∧
    ¬ IsReducible (conjugateDiagram 5 diagramE) 3 :=
  irreducible_transpose

end CounterexampleEtzion
