# Counting with one positive equation

**From $k$-cliques to $3k+1$ almost equal, pairwise coprime weights**
Standalone preprint package · 15 December 2026

[Read the paper](paper/sparse.pdf) · [LaTeX source](paper/sparse.tex) · [Verification scope](VERIFICATION_SCOPE.md) · [Verification script](checks/verify_sparse.py) · [Check log](evidence/verify_sparse.log)

## Summary

This paper gives a deterministic polynomial-time single-query metric reduction from counting solutions of any finite binary constraint satisfaction problem on $k$ variables (in particular, counting $k$-cliques in a dense graph) — as well as counting signed binary list $k$-SUM solutions with repetitions — to a single evaluation of Sylvester's denumerant $\mathcal{D}_a(B) = \#\{x \in \mathbb{Z}_{\ge 0}^d : a \cdot x = B\}$ with **linear dimension** $d = 3k + 1$:

- **Pairwise coprime, irredundant, arbitrarily close weights (Theorem 1.1):** For any binary rational $\eta > 0$, the constructed weights $a_1, \dots, a_{3k+1} > 1$ are pairwise coprime, irredundant, and satisfy $\max_i a_i \le (1 + \eta) \min_i a_i$. The core arithmetic tool (Lemma 2.1, proved self-contained in §§5–7) realizes sparse periodic interval tables modulo a large integer $W$ via a three-weight denumerant whose additive constant vanishes modulo $W$, using quadratic Lagrange interpolation of Bernoulli differences and continued-fraction Dedekind reciprocity.
- **Aardal–Lenstra weights (Corollary 1.2):** For any fixed $\delta > 0$, the weights may be supplied in Aardal–Lenstra form $a_i = M p_i + N r_i$ with $\gcd(M, N) = 1$ and $1 \le p_i, r_i \le \min(M, N)^\delta$, complementing algorithms parameterized by $\max_{i,j}|p_i r_j - p_j r_i|$.
- **Rational right simplices (Corollary 1.3):** The same source counts reduce to a single lattice-point count $\mathcal{K}_a(B) = \#\{x \in \mathbb{Z}_{\ge 0}^d : a \cdot x \le B\}$ with $3k + 2$ pairwise coprime axis weights, or $3k + 3$ irredundant $(1+\eta)$-close pairwise coprime weights.

The reductions establish $\#\mathsf{W}[1]$-hardness in the number of variables $d$ (and imply that any $f(d) L^{o(d)}$ exact algorithm would give a $g(k) n^{o(k)}$ algorithm for counting $k$-cliques), addressing the binary-equation regime of Nadja Betzler's Dagstuhl Seminar 09511 open problem.

## Verification scope

| Component | Scope | Reference |
| --- | --- | --- |
| Lean 4.36.0 (`Lookup.solution`, `Upper.Sparse`, `Upper.Compression`) | Finite shifted Dedekind reciprocity (Lemma 6.2, isolated literal statement match), continued-fraction mod-$N^2W$ normalization & anchor removal (taking counting profile and interpolation as hypotheses), and row-compression equivalence, coprimality, and simplex fibre congruence. Full cold replay + `nanoda`, `lean4lean`, `leanchecker-paranoid`, `leanchecker` in complete `research02` receipt and `research03` replay (standard axioms only). | [VERIFICATION_SCOPE.md](VERIFICATION_SCOPE.md) |
| Standalone Python audit | 195 exact rational reciprocity checks (incl. ties), end-to-end 3-coin sparse filter for $q=5$ (1,459-bit $b$) and composite $q=9$ (1,509-bit $b$, subperiods 3, 9) via independent $O(N\log b)$ floor-sum counter, CRT clique & signed $k$-SUM encodings, Lemma 4.1 compression & Aardal–Lenstra weights, and both Corollary 1.3 simplex conversions. | [checks/verify_sparse.py](checks/verify_sparse.py), [evidence/verify_sparse.log](evidence/verify_sparse.log) |
| Written proofs | Lemma 5.1 interpolation, Lemma 6.3 & §7 prefix-sum counting identity, §3 CRT/list encodings, Theorem 1.1, Corollary 1.2, close-weight simplex lift, and bit-cost bounds. | [paper/sparse.tex](paper/sparse.tex), [paper/sparse.pdf](paper/sparse.pdf) |

## Reproducing the checks and building the PDF

From the package root, run the deterministic standard-library Python check:

```sh
python3 -I -B checks/verify_sparse.py
```

Compare output with `evidence/verify_sparse.log` (output is 100% deterministic):

```sh
python3 -I -B checks/verify_sparse.py | diff -u evidence/verify_sparse.log -
```

To rebuild `paper/sparse.pdf` reproducibly with a local TeX Live / TinyTeX installation (strict mode: fails on any LaTeX warning or overfull box; set `PDFLATEX=/path/to/pdflatex` if not in `PATH`):

```sh
sh paper/build.sh
```

To verify file integrity before rebuilding:

```sh
shasum -a 256 -c SHA256SUMS
```

(A different local TeX distribution may produce slightly different PDF bytes.)

## Provenance and disclosure

This is an AI-assisted standalone preprint package prepared for independent review and has not undergone independent human peer review. The project maintainer initiated and directed the investigation; AI assistants and automated proof tools contributed to the mathematics, Lean formalization, testing, independent refereeing, and writing. Author identity is intentionally omitted from this package.

No claim of priority is made from local archive digests. Literature checks against open databases (arXiv, web indices, and cited primary sources) found no prior proof of the main linear-dimension denumerant hardness theorems, but an independent human specialist check in MathSciNet and zbMATH is recommended prior to journal submission.

## Lean sources and verification

The local proof sources in this package match the completed research04 integrated run. See the [included source digests](evidence/research04-summary.json) and [verification scope](VERIFICATION_SCOPE.md). To rebuild just this selection in a temporary output directory, run the following from the package root with Lake, Lean 4.36.0 and Python 3.11 or later. The first two commands fetch dependencies.

~~~
(cd lean && lake update && lake exe cache get && lake env sh check.sh)
~~~

All 7 local modules and the audit file compiled in isolation using the existing public dependency cache. The [fresh kernel replay](evidence/standalone-lean.log) passed with only standard Lean axioms. The [earlier verification summary](evidence/research04-summary.json) records a larger project build. A clean installation needs network access and space for Mathlib.
