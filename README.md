# A counterexample to the Etzion–Silberstein conjecture, in Lean 4

A Lean 4 / Mathlib formalization of

> Jitendra Prajapati, *A counterexample to the Etzion–Silberstein conjecture*,
> [arXiv:2608.08478v2](https://arxiv.org/abs/2608.08478v2).

- Palomar Registry: [PALOMAR-2026-12-03-000107 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000107)
- Zenodo archive: [10.5281/zenodo.24797214](https://doi.org/10.5281/zenodo.24797214) (all versions);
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
- `diagramE := ![5, 5, 5, 5, 1, 1]`.

It states two theorems:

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

Both are proved in [`Solution.lean`](Solution.lean) with no `sorry` and no axioms beyond `propext`,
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

The paper's rank-two filter is replaced by an equivalent test on functionals, and the 70 surviving
kernels are reduced to 4 orbit representatives under the 900 left–right automorphisms of the
field-class code. Both steps are proved sound in Lean.

The certificates are generated by [`tools/gen_certs.py`](tools/gen_certs.py), whose only inputs are the
three class representatives and the eleven generators printed in the paper:

```bash
python3 tools/gen_certs.py CounterexampleEtzion/Lemmas/Cert          # regenerate
python3 tools/gen_certs.py --check CounterexampleEtzion/Lemmas/Cert  # compare with the committed files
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

`lake build` reports `sorry` only for the two deliberate placeholders in `Challenge.lean`, which states
the theorems without proving them. CI runs the same build, the statement comparison and an external
kernel replay on every push to `main`.

To submit a formalization of this kind to the Palomar Registry, a responsible author or maintainer
uses the submission form at https://submit.palomar-registry.org/.

## Not formalized

The paper's row-cone propagation identity (Section 7), the infinite families of counterexamples at every
distance `d ≥ 3`, the remarks on the transposed diagram and on minimality, and the consequence for the
puncturing–inclusion MRD conjecture.

## Credits

The mathematics is Jitendra Prajapati's ([arXiv:2608.08478v2](https://arxiv.org/abs/2608.08478v2)). The
conjecture and the bound are due to T. Etzion and N. Silberstein, *Error-correcting codes in projective
spaces via rank-metric codes and Ferrers diagrams*, IEEE Trans. Inform. Theory 55 (2009), 2909–2919.

Formalized by David I. Goldstick, with AI assistance described under `automation` in
[`formalization.yaml`](formalization.yaml). Built on Lean 4 and Mathlib, from the
[`palomar-agent-template`](https://github.com/theoremradar/palomar-agent-template). To cite this
formalization, use [`CITATION.cff`](CITATION.cff).

Licensed under the Apache License 2.0 ([`LICENSE`](LICENSE)).
