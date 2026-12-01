# Upper-bound feasibility spike

Scratch generators from the Stage 2 feasibility test for the upper bound
`dim C ≤ 11` (arXiv:2608.08478v2, Theorem 1). They are kept so the spike can be
reproduced; they are **not** part of the formal proof. In the final formalization
all data (MRD class representatives, `V_N` bases, clause sets) must be derived
inside Lean, and the search pruning must carry a Lean soundness proof.

Matrices are 16-bit integers: bit `4i + j` is entry `(i, j)` of a 4×4 binary matrix
(the paper's convention).

## Route (differs from the paper)

The paper's rank-two filter (`A₂(K) = 105`) is replaced by an equivalent test that
needs no orbit enumeration: a codimension-two kernel `K ≤ U` can survive only if every
nonzero functional in its annihilator is *good*, i.e. vanishes on none of the 35
spaces `V_N = {M ∈ U : N ≤ ker M}`. This reproduces the paper's counts (70 raw surviving
kernels in the field class, none in classes II and III).

## Files

| File | Purpose |
|---|---|
| `skeptic.py` | Checks the explicit dimension-11 code's rank distribution and `ν_min(E,3) = 12` |
| `proto.py` | Good-functional filter for the three MRD class representatives |
| `sat.py`, `sat2.py` | Lift-system search for the 70 surviving kernels (without / with unit propagation) |
| `certgen.py` | Emits a token-stream refutation certificate per kernel (semantics mirror `SatChecker.lean.in`) |
| `classify.py` | Sizes the spread-set classification (5 conjugacy classes of `B`, 324 normalized spaces) |
| `mksat.py`, `mkfilter.py`, `mkclass.py` | Emit Lean kernel-check slices (`decide +kernel`) |
| `SatChecker.lean.in` | Lean certificate checker template used by `mksat.py` |
| `bench.sh` | Micro-benchmark for invertibility tests |
| `common.py` | Shared GF(2) 4×4 helpers for the optimized generators |
| `orbits.py` | Left–right automorphisms of the field-class code (900) and the 4 orbits of the 70 kernels, with a mapping `(A, B)` from each kernel to its cheapest orbit representative |
| `classcerts.py` | Reduced classification: `T₀`, normalization of `B` (5 conjugacy classes) and of `C` (centralizer of `B`), and a left–right certificate placing each of the 182 normalized spaces in one of the three classes |
| `mkopt.py`, `OptPrims.lean.in`, `OptSat.lean.in` | Emit `Opt.lean`, the optimized slice of the whole computation, using the accelerated `Nat` primitives directly |
| `run.sh` | Regenerates everything into a work directory outside the repository |

## Normalizations and counts

The space counts depend on the normalization, so they differ between files:

- `classify.py`: 324 distinct spaces spanned by `I`, a canonical `B` (one of 5 conjugacy classes)
  and any `C, D`. Every binary 4-dimensional spread set is left–right equivalent to one of these.
- `classcerts.py`: 182 distinct spaces, after also normalizing `C` under the centralizer of `B`.
  Each carries a left–right certificate into one of the three classes.
- The paper (Section 4) counts 19,936 normalized spaces containing the identity under its own,
  weaker normalization; the three classes are the same.

## Optimizations (second pass)

1. **Orbit reduction for the lift systems:** the 70 surviving kernels form 4 orbits (sizes 30, 5, 30, 5)
   under the 900 left–right automorphisms of the field-class code. Only the cheapest representative
   of each orbit is refuted (1,513 search nodes instead of 30,514); each kernel carries a certificate
   `(A, B)` with `A K B = K_rep`.
2. **Reduced classification:** `T₀ = {X : X, X + I invertible}` is scanned once; `T_B` is a filter of
   `T₀`; `C` is normalized under the centralizer of `B` (77k pair checks instead of 526k).
3. **Primitives without instance layers:** `Nat.ble`/`Nat.beq`/`Nat.xor` directly instead of `!=`/`==`
   (which reduce through `Nat.decEq`), about 3× faster per check.

```bash
tools/upper-bound-spike/run.sh /tmp/etzion-spike
```
