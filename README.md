# Two-colour weak Schur numbers

W(k) = least N such that every 2-colouring of 1..N has k distinct numbers and their sum, all of one colour.

**Theorem (22 Dec 2026, proof verified in Lean 4; not yet peer reviewed):** for every k >= 5

    W(k) = k(k^2+2k-1)/2 + (k-1) * max( k-1, max over s of s(k-2-2s)/2 )

- 5 <= k <= 19: this is (k^3+4k^2-5k+2)/2, the known lower bound of Ahmed, Boza, Revuelta, Sanz (2023).
- k >= 20: strictly larger than that bound. A three-block colouring is optimal.

## Lean proof

`lean/` holds a complete formal proof with Mathlib: no `sorry`, only the standard axioms `propext`, `Classical.choice`, `Quot.sound`.
To trust the result you only need to read `Mono`, `M2` and `F` in `lean/WeakSchur/Defs.lean` and the statements in `lean/WeakSchur/Main.lean`:

- `two_colour_weak_schur`: for k >= 5, `F k` is the least N such that every 2-colouring has the wanted solution.
- `mono_iff`: `Mono` says the same as x1 + ... + xk = y with distinct xi in 1..N and y <= N.
- `two_colour_weak_schur_small`, `F_large`: the closed forms for 5 <= k <= 19 and k >= 19.

Check it yourself (needs [elan](https://github.com/leanprover/elan)):

    cd lean
    lake exe cache get
    lake build

The build prints the axioms used. On 22 Dec 2026 it was also re-checked with `leanchecker` and with the independent checker Nanoda (9,941 declarations, no errors).

## Files

| File | What it is |
|---|---|
| `paper.pdf`, `paper.tex` | statement and full proof |
| `lean/` | the formal proof, one file per part of the paper |
| `proof.py` | the proof as a program: turns any colouring of 1..W(k) into a solution, asserting every inequality |
| `test_random.py k secs` | attacks `proof.py` with random and near-extremal colourings |
| `check_paper.py` | the numerical inequalities, exactly, for k = 5..400 |
| `lower.py`, `lower2.py` | the extremal colourings, checked from the definition for k = 5..40 |
| `w2b.cpp` | exhaustive search `./w2b k N secs`; confirms W(k) for k = 5..13 |
| `look.py`, `lazy.py`, `leaf.py`, `exc.py`, `part.py`, `lemma2.py` | earlier pilot experiments |

`lemma2.py` and the pilot were written for the first guess, (k^3+4k^2-5k+2)/2 for all k, which is false from k = 20 on.
