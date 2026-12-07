# Linear-Surplus Ramsey Multiplicity and Exact Stability for Odd Cycles

Yuanhongde Wang · 7 December 2026 · math.CO · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24940191.svg)](https://doi.org/10.5281/zenodo.24940191)

[Read the preprint](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Verification record](BUILD_STATUS.txt)

For some absolute $\varepsilon>0$ and every sufficiently large odd $k$, the result holds simultaneously for $2k-1\le N\le 2k-1+\varepsilon k$. Write $a=\lceil N/2\rceil$ and $b=\lfloor N/2\rfloor$. The first two distinct monochromatic cycle counts are

$$
F=\frac{(k-1)!}{2}\left[\binom{a}{k}+\binom{b}{k}\right],
\qquad F+\frac{(b-2)!}{(b-k+1)!}.
$$

Two red cliques of balanced orders with a blue cut give the minimum, as does recoloring one cut edge red. The unique runner-up up to relabeling and color exchange has two red cut edges with a common center on the larger side (either side when equal). At $N=2k-1$ the gap is $(k-3)!$. The proof uses the surplus-zero case of Proposition 2 of Ting Huang, Junying Lu, Jiabao Yang, and Yaojun Chen to obtain the uniform window. [Source preprint, v2](https://arxiv.org/abs/2609.07285v2)

The finite search classifies all colorings attaining either of the first two values for $C_5$ on orders 9–18, $C_7$ on orders 13–16, and $C_9$ on orders 17–18. The threshold pairs are $(12,14)$, $(360,384)$, and $(20160,20880)$. For $C_5$ on $K_{10}$ a matching ties the star. On orders 12–18 the matching alone attains the second value. [Full enumeration transcript](scripts/results.txt)

## Reproduce the finite classification

Run from the repository root with Bash and Python 3.10 or later. The verifier uses the standard library and starts from the empty graph. It compares canonical adjacency matrices through the second-value bound and independently counts cycles on the witnesses. The last line in each block gives the order, cap, and number of surviving classes at every level.

```bash
set -o pipefail
OPENBLAS_NUM_THREADS=1 python3 -B scripts/verify.py | diff -u scripts/results.txt -
```

Success produces no output and exit status zero. [Verifier](scripts/verify.py)

## Check the arithmetic in Lean

The Lean file proves the split formula from the ordered traversal count, converts the star excess into a factorial quotient, specializes both counts at the threshold, and evaluates the two witness values on every finite row. The structural proof is in Sections 2 and 3 of the paper. The finite lower bounds and isomorphism classifications are in Section 4 and the Python verifier.

```bash
PATH="$HOME/.elan/bin:$PATH" lake --dir "$HOME/open-math-agents/.oma/formal-conjectures" env lean lean/OddCycleRamseyMultiplicity.lean
```

The command uses the installed Lean 4.33.1 and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. On another machine, point `--dir` to a built mathlib environment at that revision and run the command from this repository. The checked file emits the axiom dependencies for every theorem. [Lean source](lean/OddCycleRamseyMultiplicity.lean) · [Verification log](lean/verification.log)

## Build the PDF

```bash
cd paper && pdflatex -halt-on-error main.tex && bibtex main && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex
```

## Citation and licenses

The preferred citation is the preprint by Yuanhongde Wang. The Zenodo DOI is pending. [Citation metadata](CITATION.cff)

The manuscript and its PDF are licensed under CC BY 4.0. The verification code and accompanying software documentation use the MIT License. [Manuscript license](paper/LICENSE) · [Software license](LICENSE)
