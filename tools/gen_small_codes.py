#!/usr/bin/env python3
"""Generate the data of `CounterexampleEtzion/Lemmas/Small.lean` (Remark 8: E4 and E5).

Usage (from the repository root):
    python3 tools/gen_small_codes.py            # print the Lean data
    python3 tools/gen_small_codes.py --check    # compare with Small.lean, write nothing

Inputs: the two E4 matrices printed in arXiv:2608.08478v2, Remark 8, and the E5 basis in
`.arxiv/2608.08478v2/source/anc/e5_dim6_certificate.json` (column masks, bit r = row r, bit 0
the top row). The script re-encodes each matrix row-major (bit n*i+j = entry (row i, column j)),
checks support, dimension and minimum rank over GF(2), and picks greedily a list of 3x3 minors
such that every nonzero codeword has one of them nonzero.

Nothing produced here is trusted: Lean re-checks the support of each generator and the minor
cover of every nonzero codeword by `decide` (`gensE*_supp`, `minorsE*_ok`).
"""
import itertools
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
E5_JSON = os.path.join(ROOT, ".arxiv/2608.08478v2/source/anc/e5_dim6_certificate.json")
SMALL = os.path.join(ROOT, "CounterexampleEtzion/Lemmas/Small.lean")

E4_HEIGHTS, E4_M, E4_N = [3, 3, 1, 1], 3, 4
E4_MATS = [[[0, 1, 1, 0], [0, 1, 0, 0], [1, 1, 0, 0]],
           [[0, 1, 1, 1], [1, 0, 0, 0], [0, 1, 0, 0]]]
E5_HEIGHTS, E5_M, E5_N = [4, 4, 4, 1, 1], 4, 5


def bit(x, m, n, i, j):
    return (x >> (n * i + j)) & 1


def encode(mat, n):
    return sum(v << (n * i + j) for i, row in enumerate(mat) for j, v in enumerate(row))


def rank2(vecs):
    basis = []
    for v in vecs:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)


def rank_mat(x, m, n):
    return rank2([(x >> (n * i)) & ((1 << n) - 1) for i in range(m)])


def det3(x, m, n, rows, cols):
    a = [[bit(x, m, n, r, c) for c in cols] for r in rows]
    return (a[0][0] * (a[1][1] * a[2][2] ^ a[1][2] * a[2][1])
            ^ a[0][1] * (a[1][0] * a[2][2] ^ a[1][2] * a[2][0])
            ^ a[0][2] * (a[1][0] * a[2][1] ^ a[1][1] * a[2][0])) & 1


def xor_sel(gens, s):
    out = 0
    for k, g in enumerate(gens):
        if (s >> k) & 1:
            out ^= g
    return out


def build(name, gens, heights, m, n):
    for g in gens:
        for i in range(m):
            for j in range(n):
                assert not (heights[j] <= i and bit(g, m, n, i, j)), (name, "support")
    assert rank2(gens) == len(gens), (name, "dimension")
    words = [xor_sel(gens, s) for s in range(1, 2 ** len(gens))]
    assert all(rank_mat(w, m, n) >= 3 for w in words), (name, "min rank")
    minors = [(r, c) for r in itertools.combinations(range(m), 3)
              for c in itertools.combinations(range(n), 3)]
    left, cover = set(range(len(words))), []
    while left:
        best = max(minors, key=lambda t: sum(det3(words[w], m, n, *t) for w in left))
        cover.append(best)
        left = {w for w in left if not det3(words[w], m, n, *best)}
    return cover


def lean_minors(cover):
    return ", ".join(f"(({r[0]}, {r[1]}, {r[2]}), ({c[0]}, {c[1]}, {c[2]}))" for r, c in cover)


def main():
    gens4 = [encode(M, E4_N) for M in E4_MATS]
    with open(E5_JSON) as f:
        cols = json.load(f)["basis_column_masks"]
    gens5 = [sum(((cm[j] >> i) & 1) << (E5_N * i + j) for i in range(E5_M) for j in range(E5_N))
             for cm in cols]
    out = {
        "gensE4": str(gens4),
        "gensE5": str(gens5),
        "minorsE4": lean_minors(build("E4", gens4, E4_HEIGHTS, E4_M, E4_N)),
        "minorsE5": lean_minors(build("E5", gens5, E5_HEIGHTS, E5_M, E5_N)),
    }
    if "--check" in sys.argv:
        src = open(SMALL).read()
        ok = True
        for key in ("gensE4", "gensE5"):
            got = re.search(rf"def {key} : List ℕ := (\[[^\]]*\])", src).group(1)
            ok &= got.replace(" ", "") == out[key].replace(" ", "")
        for key in ("minorsE4", "minorsE5"):
            got = re.search(rf"def {key} :[^=]*:=\s*\[(.*?)\]\n", src, re.S).group(1)
            ok &= " ".join(got.split()) == out[key]
        print("PASS: Small.lean data matches" if ok else "FAIL: Small.lean data differs")
        sys.exit(0 if ok else 1)
    for k, v in out.items():
        print(f"{k}: {v}")


if __name__ == "__main__":
    main()
