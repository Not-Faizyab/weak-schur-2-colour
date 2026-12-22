# Two-colour weak Schur numbers

**Syed Faizyab Mujtaba** · [Paper (PDF)](paper.pdf) · [Lean 4 proof](lean/WeakSchur/Main.lean) · [Zenodo: 10.5281/zenodo.25540318](https://doi.org/10.5281/zenodo.25540318)

Colour the integers 1, 2, …, N with two colours. How large must N be before some k *different* numbers and their sum are guaranteed to share a colour? The least such N is the two-colour weak Schur number, written W(k) here and WS_k(2) in the literature.

**Theorem.** For every integer k ≥ 5, with no upper limit,

```math
W(k)=\frac{k(k^2+2k-1)}{2}+(k-1)\max\left\lbrace k-1,\ \max_{0\le s\le k-1}\frac{s(k-2-2s)}{2}\right\rbrace
```

| k | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 19 | 20 | 21 |
|---|---|---|---|---|---|---|---|---|---|---|
| W(k) | 101 | 166 | 253 | 365 | 505 | 676 | 881 | 4105 | 4770 | 5511 |

- **5 ≤ k ≤ 19:** W(k) = (k³ + 4k² − 5k + 2)/2. This is the lower bound of [Ahmed, Boza, Revuelta and Sanz (2023)](https://link.springer.com/article/10.1007/s11139-023-00760-y), who proved equality for k = 6 and 7.
- **k ≥ 20:** W(k) is strictly larger than that bound, and W(k) = (9/16)k³ + (11/16)k² + O(k).

**Optimal colourings.** The theorem also comes with a complete list of the best colourings, those of 1, …, W(k) − 1 without a solution. Up to swapping the colours there is exactly one for 5 ≤ k ≤ 18, two for k = 19, and for k ≥ 20 one, or two if k is divisible by 4.

**More colours.** For n colours, a similar block colouring gives WS_k(n) ≥ (1 − 1/(2n))ⁿ kⁿ⁺¹ (1 + o(1)). The best constant I found in the literature is 1/2. For two colours the constant 9/16 is best possible, by the theorem. Extending an optimal 2-colouring by a third colour also gives WS_k(3) ≥ (k + 1) W(k) + (k² − 5k + 2)/2 for k ≥ 19, which beats the 2023 bound for three colours for every k ≥ 20. For example WS_20(3) ≥ 100321, compared with 99922.

**Status:** the proofs are verified in Lean 4 but have not been peer reviewed. I know of no earlier proof. If you do, please open an issue.

## A quick example: k = 20

The 2023 bound gives W(20) ≥ 4751. This colouring of 1, …, 4769 does better:

| Numbers | Colour |
|---|---|
| 1 – 4 | red |
| 5 – 289 | blue |
| 290 – 4769 | red |

- **Blue:** 20 different blue numbers add up to at least 5 + 6 + … + 24 = 290, which is not blue.
- **Red:** 20 different red numbers add up to at least (1 + 2 + 3 + 4) + (290 + … + 305) = 4770, which is past the end.

So W(20) ≥ 4770, and the theorem says this is exact.

## Check the Lean proof

The proof in [`lean/`](lean) uses Mathlib. It has no `sorry` and depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. You need [elan](https://github.com/leanprover/elan), which installs the right Lean version:

```bash
cd lean
lake exe cache get
lake build
```

The build ends by printing the axioms used. To be sure that the right statement is proved, read the short definitions `Mono`, `M2` and `F` in [`Defs.lean`](lean/WeakSchur/Defs.lean) and these theorems in [`Main.lean`](lean/WeakSchur/Main.lean):

| Theorem | What it says |
|---|---|
| `two_colour_weak_schur` | for k ≥ 5, `F k` is the least N that works |
| `optimal_colourings` | the complete list of optimal colourings, for every k ≥ 5 |
| `mono_iff` | `Mono` means x₁ + … + x_k = y with different xᵢ in 1..N, y ≤ N, all of one colour |
| `two_colour_weak_schur_small` | the closed form for 5 ≤ k ≤ 19 |
| `F_large` | the closed form for k ≥ 19 |
| `block_colouring` (in [`Colours.lean`](lean/WeakSchur/Colours.lean)) | the block colourings for any number of colours |
| `extension`, `three_colours`, `three_colours_exists` (same file) | extending a 2-colouring by a third colour, and the better three-colour bound for every k ≥ 20 |

The proofs were also accepted by the independent checker [Nanoda](https://github.com/ammkrn/nanoda_lib).

## Run the other checks

These are extra tests for finitely many k. The proof covers all k ≥ 5 and does not depend on them. They need Python 3, and a C++ compiler for the search.

```bash
python3 lower.py              # extremal colourings, checked from the definition
python3 more_colours.py       # colourings with 3 to 5 colours, and the comparison for 3 colours
python3 check_paper.py        # the inequalities of the main proof, exactly, for k = 5..400
python3 test_random.py 12 10  # the proof as a program, on random colourings (k = 12, 10 seconds)
```

```bash
g++ -O3 -march=native -o w2b w2b.cpp
./w2b 8 364 60                # finds a colouring of 1..364 without a solution
./w2b 8 365 60                # exhaustive search: none exists for 1..365
```

| File | What it is |
|---|---|
| [`paper.tex`](paper.tex) | source of the paper |
| [`proof.py`](proof.py) | the proof as a program: finds a solution in any colouring of 1..W(k) and asserts every inequality on the way |
| [`w2b.cpp`](w2b.cpp) | exhaustive search; confirms W(k) for k = 5..13 ([k = 13 output](search_k13.txt)) |
| [`count.cpp`](count.cpp) | lists all optimal colourings by exhaustive search (used for k = 5..11) |
| [`lower2.py`](lower2.py) | the extremal colourings for k = 5..40 |
| [`pilot/`](pilot) | early experiments, kept for the record |

## Use of AI

The theorem, proof, Lean code, programs and text were produced with substantial help from the AI system Claude (Anthropic). Syed Faizyab Mujtaba chose to pursue the problem and directed the work.

## Licence

The code, including the Lean proof, is under the [MIT licence](LICENSE). The paper (`paper.tex`, `paper.pdf`) is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), as on Zenodo.

## How to cite

> S. F. Mujtaba, *Two-colour weak Schur numbers for sums of k distinct integers*, preprint, 2026. https://doi.org/10.5281/zenodo.25540318

The DOI [10.5281/zenodo.25540317](https://doi.org/10.5281/zenodo.25540317) always leads to the latest version.

## References

- T. Ahmed, L. Boza, M. P. Revuelta, M. I. Sanz, [Exact values and lower bounds on the n-color weak Schur numbers for n = 2, 3](https://link.springer.com/article/10.1007/s11139-023-00760-y), *Ramanujan J.* 62 (2023), 347–363.
- T. Ahmed, L. Boza, M. P. Revuelta, M. I. Sanz, [Lower bounds and exact values of the 2-color off-diagonal generalized weak Schur numbers](https://doi.org/10.1016/j.procs.2023.08.261), *Procedia Comput. Sci.* 223 (2023), 403–405.
- L. Boza, M. P. Revuelta, M. I. Sanz, [A general lower bound on the weak Schur number](https://doi.org/10.1016/j.endm.2018.06.024), *Electron. Notes Discrete Math.* 68 (2018), 137–142.
- OEIS [A365190](https://oeis.org/A365190), the weak Schur numbers for 2-coloring.
