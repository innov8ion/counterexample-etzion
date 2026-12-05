# A counterexample to the Etzion–Silberstein conjecture, in Lean 4

A Lean 4 / Mathlib formalization of

> Jitendra Prajapati, *A counterexample to the Etzion–Silberstein conjecture*,
> [arXiv:2608.08478v2](https://arxiv.org/abs/2608.08478v2).

- Palomar Registry: [PALOMAR-2026-12-03-000107 v2](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000107)
- Zenodo archive: [10.5281/zenodo.24797214](https://doi.org/10.5281/zenodo.24797214) (all versions);
  version 2.0.0 is [10.5281/zenodo.24855678](https://doi.org/10.5281/zenodo.24855678),
  version 1.0.0 is [10.5281/zenodo.24797215](https://doi.org/10.5281/zenodo.24797215)

## What the paper proves

Etzion and Silberstein (2009) bounded the dimension of a linear rank-metric code whose matrices are
supported on a Ferrers diagram, and conjectured that the bound is attained for every Ferrers diagram,
every minimum rank distance and every finite field.

The paper shows that this fails over the binary field. Take the Ferrers diagram `E` with column heights
`(5, 5, 5, 5, 1, 1)` and minimum rank distance `3`:

- the Etzion–Silberstein bound is `12`;
- there is a binary linear code of dimension `11` supported on `E` whose nonzero matrices all have
  rank at least `3`;
- every such code has dimension at most `11` (Theorem 1).

So the largest dimension is `11`, below the bound, and the conjecture is false (the Corollary in
Section 6).

The paper then propagates the counterexample (Section 7). The *row cone* of a diagram with bound
`b > 0` at distance `d` adds one row on top and `b` one-dot columns; it keeps the bound and the
largest dimension when the distance goes up by one (Proposition 9). Starting from `E` this gives
an infinite family `𝓔_t` with bound `12` and binary optimum `11` at distance `t + 3`, and the same
for the transposed diagrams (Corollary 10, with Remark 7 at `t = 0`); so for every distance
`d ≥ 3` some Ferrers diagram misses the bound over the binary field, and it can be chosen so that
the pair is *irreducible* in the sense of Couvée and Neri: no Ferrers diagram that differs from it
in one cell has its reduction edge pointing to it (Corollary 11). The smaller diagrams `(3, 3, 1, 1)` and `(4, 4, 4, 1, 1)`
attain their bounds `2` and `6` (Remark 8). Citing Couvée and Neri, the paper calls `E`, the
family `E_n = (n − 1, …, n − 1, 1, 1)` it belongs to, and the transposed diagram `(6, 4, 4, 4, 4)`
irreducible at distance `3` (Introduction, Remarks 7 and 8).

Couvée and Neri conjectured that for `1 < d < n` and every finite field there is a code of
`n × (n − 1)` matrices of dimension `n(n − d)` and minimum rank distance `d` whose puncturing on
one row lies in a code of `(n − 1) × (n − 1)` matrices of dimension `(n − 1)(n − d + 1)` and
minimum rank distance `d − 1`. The paper notes that Theorem 1 disproves the instance `n = 5`,
`d = 3` over the binary field (Section 6).

The paper also gives the rank distributions of its explicit codes: the dimension-11 code on `E`
has `605`, `1098` and `344` nonzero codewords of rank `3`, `4` and `5`; the codes it builds
recursively for `𝓔_t` have the same counts at ranks `t + 3`, `t + 4` and `t + 5`; and its code on
`(4, 4, 4, 1, 1)` has `57` and `6` of rank `3` and `4`.

## What the Lean statement says

The trusted statement is [`Challenge.lean`](Challenge.lean), written with Mathlib's own notions
(`Matrix`, `ZMod 2`, `Submodule`, `Module.finrank`, `Matrix.rank`). It defines, following the paper's
Section 2 (rows and columns indexed from `0`):

- `IsFerrersDiagram m c`: the column heights `c` are nonincreasing, every column is nonempty, and some
  column has the full height `m`;
- `SupportedOn c M`: the matrix `M` vanishes at every position `(i, j)` with `c j ≤ i`;
- `MinRankAtLeast C d`: every nonzero matrix in the subspace `C` has rank at least `d`;
- `esBound c d`: the minimum over `0 ≤ j < d` of the cuts `∑ i ≥ j, max(0, c i − d + j + 1)`;
- `EtzionSilbersteinConjecture`: for every finite field, every Ferrers diagram and every `d ≥ 1`, some
  subspace supported on the diagram with minimum rank at least `d` has dimension equal to the bound;
- `diagramE := ![5, 5, 5, 5, 1, 1]`;
- `rowCone c b`: the column heights `(c₁ + 1, …, cₙ + 1, 1, …, 1)` with `b` trailing ones;
- `codeDimensions F m c d`: the set of dimensions of linear codes of `m × n` matrices over `F`
  supported on `c` with minimum rank at least `d`, so that the paper's optimum `κ_F(𝒟, d)` is the
  number `a` with `IsGreatest (codeDimensions F m c d) a`;
- `diagramFamily t`: the diagram `𝓔_t`, in closed form (four columns of height `t + 5`, two of
  height `t + 1`, then twelve columns of each height `t, t − 1, …, 1`);
- `conjugateDiagram m c`: the transposed diagram;
- `diagramE4 := ![3, 3, 1, 1]` and `diagramE5 := ![4, 4, 4, 1, 1]`;
- `rankCount C k`: the number of matrices of rank `k` in the code `C`;
- `genE`, `codeE`: the eleven generators displayed in the paper's Section 6, as matrices, and
  their span;
- `genFamily t`, `codeFamily t`: the recursively constructed generators after Corollary 10
  (`M_i^(t+1)` has `e_i` in the new top row and `M_i^(t)` below it) and their span;
- `genE5`, `codeE5`: the six generators of the code of Remark 8, from the paper's verification
  package (`anc/e5_dim6_certificate.json` in the arXiv source), and their span;
- `IsReducible c d`: the pair is reducible in the sense of Couvée and Neri
  ([arXiv:2604.27868v1](https://arxiv.org/abs/2604.27868v1), Definitions 3.2 and 3.4), for column
  heights with no empty column. Some Ferrers diagram that differs from `c` in one cell reduces to
  it: one with a cell removed and the same bound, or one with a cell added (below a column, or as
  a new column of height `1`) and the bound one larger;
- `diagramEn n`: the family `E_n = (n − 1, …, n − 1, 1, 1)` of Remark 8, with `n − 2` columns of
  height `n − 1` and two of height `1`.

Version 1 states two theorems:

```lean
theorem main_result :
    IsFerrersDiagram 5 diagramE ∧ esBound diagramE 3 = 12 ∧
    (∃ C : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 6) (ZMod 2)),
      (∀ M ∈ C, SupportedOn diagramE M) ∧ MinRankAtLeast C 3 ∧
        Module.finrank (ZMod 2) C = 11) ∧
    (∀ C : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 6) (ZMod 2)),
      (∀ M ∈ C, SupportedOn diagramE M) → MinRankAtLeast C 3 →
        Module.finrank (ZMod 2) C ≤ 11)

theorem etzionSilberstein_false : ¬ EtzionSilbersteinConjecture
```

Version 2 adds fourteen:

| Theorem | Paper |
|---|---|
| `finrank_le_esBound`: over any field, for any column heights and `d ≥ 1`, every code has dimension at most `esBound c d` | the Etzion–Silberstein bound (Section 2) |
| `rowCone_esBound`: with `b = esBound c d > 0` and `d ≥ 1`, `esBound (rowCone c b) (d + 1) = b` | Proposition 9, the bound |
| `rowCone_isGreatest_iff`: under the same hypotheses, over any field, the optimum of the row cone at `d + 1` is `a` if and only if the optimum of `c` at `d` is `a` | Proposition 9, the optimum |
| `diagramFamily_result t`: `𝓔_t` is a Ferrers diagram, with bound `12` and binary optimum `11` at distance `t + 3` | Corollary 10 |
| `conjugate_diagramFamily_result t`: the same for the transpose of `𝓔_t` | Corollary 10; Remark 7 at `t = 0` |
| `esBound_not_attained_every_distance d`: for every `d ≥ 3`, some Ferrers diagram has every binary code below the bound | Corollary 11, first sentence |
| `smaller_diagrams_attain`: `(3, 3, 1, 1)` and `(4, 4, 4, 1, 1)` have bounds `2` and `6` at distance `3`, and binary optima `2` and `6` | Remark 8 |
| `codeE_rank_distribution`: `codeE` is supported on `E`, has dimension `11`, and has `1`, `605`, `1098`, `344` members of rank `0`, `3`, `4`, `5` | Section 6, rank distribution |
| `codeFamily_rank_distribution t`: `codeFamily t` is supported on `𝓔_t`, has dimension `11`, and has `1`, `605`, `1098`, `344` members of rank `0`, `t + 3`, `t + 4`, `t + 5` | after Corollary 10 |
| `codeE5_rank_distribution`: `codeE5` is supported on `(4, 4, 4, 1, 1)`, has dimension `6`, and has `1`, `57`, `6` members of rank `0`, `3`, `4` | Remark 8, rank distribution |
| `puncturingInclusion_instance_false`: there is no binary code of `5 × 4` matrices of dimension `10` and minimum rank at least `3` whose puncturing on some row lies in a code of `4 × 4` matrices of dimension `12` and minimum rank at least `2` | Section 6, after the Corollary |
| `esBound_not_attained_irreducible d`: for every `d ≥ 3`, some Ferrers diagram `c` has `¬ IsReducible c d` and every binary code below the bound | Corollary 11, second sentence |
| `diagramEn_irreducible`: `diagramEn 4`, `5`, `6` are `(3, 3, 1, 1)`, `(4, 4, 4, 1, 1)` and `E`; for every `n ≥ 4`, `diagramEn n` is a Ferrers diagram with `n − 1` rows and `¬ IsReducible (diagramEn n) 3` | Introduction ("the irreducible diagram `E_6`"); Remark 8 ("the irreducible family") |
| `conjugate_diagramE_irreducible`: the transpose of `E` is `(6, 4, 4, 4, 4)`, a Ferrers diagram with `6` rows, and it is not reducible at distance `3` | Remark 7 ("the irreducible pair `(F₆, 3)`") |

All sixteen are proved in [`Solution.lean`](Solution.lean) with no `sorry` and no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. The differences between the Lean statement and the paper's
wording (conventions, and the extra conditions on the conjecture, which only make its negation
stronger) are listed in [`formalization.yaml`](formalization.yaml) under `fidelity.divergences`.

## How the proof is organised

The upper bound rests on a finite computation. Following the paper, a 12-dimensional code would give a
12-dimensional space of `4 × 4` matrices whose orthogonal complement is a spread set, that is, a
4-dimensional space of invertible matrices. Such spread sets fall into three classes, and no class
admits the code. The proof checks every finite step inside Lean's kernel, by `decide +kernel` on
certificates, and proves each checker sound in Lean. It uses no `native_decide`, no `bv_decide`, no
external solver and no extra axioms.

| Module | Content |
|---|---|
| `CounterexampleEtzion/Defs.lean` | The definitions of `Challenge.lean`, restated in the same order |
| `CounterexampleEtzion/Basic.lean` | `lower_bound`, `upper_bound`, the deduction of the Corollary, and non-vacuity checks |
| `Lemmas/Lower.lean` | The explicit dimension-11 code of the paper's Section 6: span, support, dimension, and a nonzero `3 × 3` minor for each of its 2047 nonzero members |
| `Lemmas/Codes.lean` | Block structure of codes on `E`, rank obstructions, and the left–right equivalences `X ↦ diag(1, A) · X · diag(B, 1)` |
| `Lemmas/Dual.lean` | The matrices orthogonal to a 12-dimensional code form a spread set (paper, Lemma 3) |
| `Lemmas/ClassSound.lean` | Every binary 4-dimensional spread set is equivalent to one of three representatives, re-derived from certificates rather than cited |
| `Lemmas/NormalForm.lean` | A 12-dimensional code is equivalent to one containing the twelve matrices of a class |
| `Lemmas/FilterSound.lean` | The good-functional filter: for classes II and III no code survives; for the field class, 70 kernels remain, in 4 orbits |
| `Lemmas/SatSound.lean`, `Lemmas/SatCore.lean` | Soundness of the refutation-certificate checker, and the resulting obstruction for each kernel |
| `Lemmas/Core.lean` | No code in normal form exists |
| `Lemmas/Checkers.lean`, `Lemmas/CheckersSpec.lean`, `Lemmas/Bits.lean` | The executable checkers on bitmask encodings, and the lemmas linking each to its Mathlib meaning |
| `Lemmas/Cert/*.lean` | Certificates (generated), each verified by a `decide +kernel` theorem; tamper tests are theorems too |
| `Lemmas/Base.lean` | The optimum of `E` at distance `3` as `IsGreatest (codeDimensions …) 11` |
| `Lemmas/RankFacts.lean` | Rank bounds for matrices with few nonzero rows or columns, deleting the top row, and the block-rank lemma for the row-cone lift |
| `Lemmas/ESBound.lean` | The Etzion–Silberstein bound: restricting a code to the positions of one cut is injective |
| `Lemmas/RowCone.lean` | Proposition 9: the cuts of the row cone, and the bijection of code dimensions (delete the top row one way, lift by an injective map into `F^b` the other) |
| `Lemmas/Family.lean` | Corollary 10 by induction on `t`: `𝓔_(t+1)` is the row cone of `𝓔_t` with `b = 12`, up to a cast of the column index |
| `Lemmas/Conjugate.lean` | Transposition: the bound and the code dimensions of a Ferrers diagram equal those of its transpose |
| `Lemmas/Small.lean` | Remark 8: explicit codes for `(3, 3, 1, 1)` and `(4, 4, 4, 1, 1)`, each nonzero member with a nonzero `3 × 3` minor |
| `Lemmas/RankCheck.lean`, `Lemmas/RankCert.lean` | The exact-rank checker (a set of independent rows that spans every row) and its soundness; the dimension and rank counts of a code from a full run |
| `Lemmas/Cert/Rank.lean` | Exact-rank certificates for every codeword of `codeE` and `codeE5` (generated), checked with `decide +kernel` |
| `Lemmas/FamilyCodes.lean` | The recursive codes: each step is a row-cone lift by a nonzero vector, so every nonzero rank goes up by exactly one |
| `Lemmas/RankDist.lean` | The three rank distributions |
| `Lemmas/Puncture.lean` | The puncturing–inclusion instance: gluing a pair of codes as in Couvée and Neri's Conjecture 7.4 into a code on a diagram (one direction of their Theorem 7.5, over any field); for `n = 5`, `d = 3` the diagram is `E` and the glued code would have dimension `12` |
| `Lemmas/Reduction.lean` | One cell changes the bound by `0` or `1`, and a bound-attaining code is carried along the edge (their Proposition 3.1, over any field); the descent to a diagram with no incoming edge |
| `Lemmas/Padding.lean` | Empty columns on the right and extra rows change neither the bound nor the dimensions of the codes |
| `Lemmas/Irreducible.lean` | Corollary 11, second sentence, from the family `𝓔_t` |
| `Lemmas/IrreducibleFamily.lean` | `(E_n, 3)` for every `n ≥ 4` and `(F₆, 3)` are irreducible: the cuts under a one-cell change, the three cuts of `E_n`, and the case analysis |

The paper's rank-two filter is replaced by an equivalent test on functionals, and the 70 surviving
kernels are reduced to 4 orbit representatives under the 900 left–right automorphisms of the
field-class code. Both steps are proved sound in Lean.

The paper proves the second sentence of Corollary 11 by citing Couvée and Neri's Corollary 3.13.
The proof here does not follow that citation. For `d ≥ 2`, the number of cells of a diagram minus
its bound never rises when an edge is followed backwards, and it bounds the number of columns and
every height; so every backward chain from `𝓔_(d-3)` ends at a diagram with no incoming edge, and
Proposition 3.1 carries a bound-attaining code forward from there to `𝓔_(d-3)`, which has none.
The theorem does not name the diagram it yields.

That `(E_n, 3)` and `(F₆, 3)` are irreducible is proved directly from `IsReducible`, not from
Couvée and Neri's classification of the irreducible pairs at distance `3` (their Theorem 6.1).
For `E_n` with `n ≥ 4` the three cuts all equal `(n − 2)(n − 3)`, and for `(6, 4, 4, 4, 4)` they
all equal `12`. A one-cell change that keeps the heights nonincreasing either removes a cell and
lowers one of the cuts, so the bound drops, or adds a cell and leaves one of the cuts unchanged,
so the bound does not rise.

The certificates are generated by [`tools/gen_certs.py`](tools/gen_certs.py), whose only inputs are the
three class representatives and the eleven generators printed in the paper:

```bash
python3 tools/gen_certs.py CounterexampleEtzion/Lemmas/Cert          # regenerate
python3 tools/gen_certs.py --check CounterexampleEtzion/Lemmas/Cert  # compare with the committed files
```

The data of `Lemmas/Small.lean` comes from [`tools/gen_small_codes.py`](tools/gen_small_codes.py):
the two matrices printed in Remark 8, and the `(4, 4, 4, 1, 1)` code from the paper's verification
package (`anc/e5_dim6_certificate.json` in the arXiv source). Lean re-checks the supports and a
nonzero minor for every nonzero codeword by `decide`. The script reads that file from `.arxiv/`,
which is not committed, so fetch the arXiv source first:

```bash
python3 scripts/fetch-arxiv.py 2608.08478v2  # fetch the arXiv source into .arxiv/
python3 tools/gen_small_codes.py --check     # compare with Lemmas/Small.lean
```

The exact-rank certificates of `Lemmas/Cert/Rank.lean` come from
[`tools/gen_rank_certs.py`](tools/gen_rank_certs.py), from the same two inputs (the Section 6
generators and the verification package's `(4, 4, 4, 1, 1)` code, so the arXiv source must be
fetched first). For each codeword it gives a set of rows; Lean checks in the kernel that those
rows are independent and span every row, and counts the ranks.

```bash
python3 tools/gen_rank_certs.py           # regenerate Lemmas/Cert/Rank.lean
python3 tools/gen_rank_certs.py --check   # compare with the committed file
```

[`tools/upper-bound-spike/`](tools/upper-bound-spike/README.md) keeps the generators of the earlier
feasibility test; they are not part of the proof.

## How to check it

You need [`elan`](https://github.com/leanprover/elan), Python 3.9+ and Ruby; the Lean toolchain is pinned
in `lean-toolchain` and Mathlib in `lake-manifest.json`.

```bash
lake exe cache get                 # prebuilt Mathlib
lake build                         # builds and kernel-checks everything
./scripts/check-lemma.sh Solution  # no sorry; only propext, Classical.choice, Quot.sound
./scripts/check-statements.sh      # Solution states exactly what Challenge.lean states
./scripts/kernels-local.sh         # replays the proof through the external kernels NanoDa and con-ron
```

`lake build` reports `sorry` only for the sixteen deliberate placeholders in `Challenge.lean`, which states
the theorems without proving them. CI runs the same build, the statement comparison and an external
kernel replay on every push to `main`.

To submit a formalization of this kind to the Palomar Registry, a responsible author or maintainer
uses the submission form at https://submit.palomar-registry.org/.

## Not formalized

The paper of H. Beeloo-Sauerbier Couvée and A. Neri
([arXiv:2604.27868v1](https://arxiv.org/abs/2604.27868v1)), which the paper cites for irreducible
pairs and for the puncturing–inclusion MRD conjecture, is not formalized. Two of its results are
proved here as lemmas, because the paper's arguments use them:

- Proposition 3.1, over any field (`Lemmas/Reduction.lean`);
- the direction of Theorem 7.5 that Section 6 needs, from a pair of codes as in the conjecture to
  a code on the diagram, over any field (`Lemmas/Puncture.lean`).

Not formalized from that paper: Propositions 3.10 and 3.12, Corollary 3.13, Theorem 6.1 (the
classification of the irreducible pairs at distance `3`), Theorem 6.6 and the other direction of
Theorem 7.5. Its displayed formula for the cuts is smaller by one in each term
than its own remark and example, which agree with the paper and with `esCut` here
(`fidelity.divergences` in [`formalization.yaml`](formalization.yaml)).

The paper calls diagrams irreducible, after Couvée and Neri, in three places: `(F₆, 3)` in
Remark 7; `E` itself in the Introduction; and "the irreducible family" `E_n` in Remark 8, which
contains `(3, 3, 1, 1)`, `(4, 4, 4, 1, 1)` and `E`. All three are proved here
(`diagramEn_irreducible` for every `n ≥ 4`, and `conjugate_diagramE_irreducible`), directly from
the definition. What the classification says beyond that is not proved: that the families `A_n`,
`G_n` and `F_n` for `n ≠ 6` are irreducible, and that no other pair at distance `3` is.

## Credits

The mathematics is Jitendra Prajapati's ([arXiv:2608.08478v2](https://arxiv.org/abs/2608.08478v2)). The
conjecture and the bound are due to T. Etzion and N. Silberstein, *Error-correcting codes in projective
spaces via rank-metric codes and Ferrers diagrams*, IEEE Trans. Inform. Theory 55 (2009), 2909–2919.
Reducible pairs and the puncturing–inclusion MRD conjecture are due to H. Beeloo-Sauerbier Couvée and
A. Neri, *Irreducible Ferrers diagrams in the Etzion–Silberstein conjecture*,
[arXiv:2604.27868v1](https://arxiv.org/abs/2604.27868v1); they cite J. Antrobus and
H. Gluesing-Luerssen, *Maximal Ferrers diagram codes: constructions and genericity considerations*,
IEEE Trans. Inform. Theory 65 (2019), 6204–6223, for their Proposition 3.1.

Formalized by David I. Goldstick, with AI assistance described under `automation` in
[`formalization.yaml`](formalization.yaml). Built on Lean 4 and Mathlib, from the
[`palomar-agent-template`](https://github.com/theoremradar/palomar-agent-template). To cite this
formalization, use [`CITATION.cff`](CITATION.cff).

Licensed under the Apache License 2.0 ([`LICENSE`](LICENSE)).
