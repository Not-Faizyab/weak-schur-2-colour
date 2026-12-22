# Two-colour weak Schur numbers

W(k) = least N such that every 2-colouring of 1..N has k distinct numbers and their sum, all of one colour.

**Result (22 Dec 2026, not yet reviewed by anyone else):** for every k >= 5

    W(k) = k(k^2+2k-1)/2 + (k-1) * max( k-1, max over s of s(k-2-2s)/2 )

- 5 <= k <= 19: this is (k^3+4k^2-5k+2)/2, the known lower bound of Ahmed, Boza, Revuelta, Sanz (2023).
- k >= 20: strictly larger than that bound. A three-block colouring is optimal.

| File | What it is |
|---|---|
| `paper.pdf`, `paper.tex` | statement and full proof |
| `proof.py` | the proof as a program: turns any colouring of 1..W(k) into a solution, asserting every inequality |
| `test_random.py k secs` | attacks `proof.py` with random and near-extremal colourings |
| `check_paper.py` | the numerical inequalities, exactly, for k = 5..400 |
| `lower.py`, `lower2.py` | the extremal colourings, checked from the definition for k = 5..40 |
| `w2b.cpp` | exhaustive search `./w2b k N secs`; confirms W(k) for k = 5..13 |
| `look.py`, `lazy.py`, `leaf.py`, `exc.py`, `part.py`, `lemma2.py` | earlier pilot experiments |

`lemma2.py` and the pilot were written for the first guess, (k^3+4k^2-5k+2)/2 for all k, which is false from k = 20 on.
