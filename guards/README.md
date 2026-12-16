# From $k$-cliques to lattice counts and volumes of integral polytopes in dimension $2k$

**Standalone preprint package · 15 December 2026**

[Read the paper](paper/guards.pdf) · [LaTeX source](paper/guards.tex) · [Verification scope](VERIFICATION_SCOPE.md) · [Verification script](checks/verify_guards.py) · [Check log](evidence/verify_guards.log)

## Summary

Addressing the exact-counting half of Nadja Betzler's Dagstuhl Seminar 09511 open problem (printed as Nadia Betzler in Demaine–Hajiaghayi–Marx, 2010), this paper gives deterministic polynomial-time reductions from counting $k$-cliques in an $n$-vertex graph to exact lattice-point counting, exact volume computation, and individual Ehrhart coefficients of bounded, full-dimensional **integral** polytopes in dimension $2k$ (or $2k+2$ for ordinary Ehrhart coefficients):

- **Unary H-counting $\#\mathrm{W}[1]$-completeness (Theorem 1.1, Proposition 1.2 & Theorem 4.1):** A **single** exact lattice count on a full-dimensional integral packing H-polytope in dimension $2k$ with **unary** data and at most $4$ variables per row recovers $c_k(G)$ via a polynomial-time metric reduction. Combined with a parsimonious membership proof in $\#\mathrm{W}[1]$, this establishes $\#\mathrm{W}[1]$-completeness even on the integral packing subclass.
- **Exact H- and V-polytope volume (Theorems 3.1 & 5.1, Corollaries 3.2 & 5.4):** Exact volume of full-dimensional integral polytopes in dimension $2k$ (with row/vertex support at most $4$) recovers $c_k(G)$ in $k+1$ unary queries or $1$ binary query, for both packing H-descriptions (via tilted interval widths) and V-descriptions (via a face-lattice-invariant vertex motion in $k$ coordinate planes).
- **Ehrhart $h^*$-vector and ordinary coefficients (Section 6):** Every nonconstant Ehrhart numerator coefficient $h_j^*$ ($1 \le j \le d$, dimension $2k$, support $4$) and every nonconstant ordinary Ehrhart coefficient $e_j$ ($1 \le j \le d$, dimension $2k+2$, support $5$) recovers $c_k(G)$ in $2k(k+1)$ unary queries or $1$ binary query, for both packing H- and V-descriptions.

All reductions use exact arithmetic and yield unconditional implications: an exact $f(d) L^{O(1)}$ algorithm in ambient dimension $d$ and input length $L$ implies $\mathrm{FPT} = \mathrm{W}[1]$, and $f(d) L^{o(d)}$ implies a $g(k) n^{o(k)}$ algorithm for counting $k$-cliques.

## Verification scope

| Component | Scope | Reference |
| --- | --- | --- |
| Lean 4.36.0 (`Guards.solution`) | Theorem 3.1 eq. (3.3): exact $k$-th forward difference of unreflected H-counts for all $n, k, m > 0$ and decidable symmetric graphs. Full cold replay + isolated literal statement check + `nanoda`, `lean4lean`, `leanchecker-paranoid`, `leanchecker` in complete `research02` receipt and `research03` replay (standard axioms only). | [VERIFICATION_SCOPE.md](VERIFICATION_SCOPE.md) |
| Standalone Python audit | Single-block 2D vertex integrality, Theorem 3.1 counts ($m=1,2$) & exact 4D volume + Corollary 3.2 binary decoding, Theorem 4.1 unary CRT ($k=2$ single-prime & $k=3$ two-prime + negative controls), 18 exact rational 4D V-polytope convex hulls (Theorem 5.1 & Lemma 5.2), and Section 6 Eulerian & prism-pyramid transfers. | [checks/verify_guards.py](checks/verify_guards.py), [evidence/verify_guards.log](evidence/verify_guards.log) |
| Written proofs | Reflection, real vertex integrality (§§2–3), Proposition 1.2, Theorem 3.1 eq. (3.2), Corollary 3.2, Theorem 4.1 (§4), Theorem 5.1 & Corollary 5.4 (§5), Section 6 transfers, and all resource bounds. | [paper/guards.tex](paper/guards.tex), [paper/guards.pdf](paper/guards.pdf) |

## Reproducing the checks and building the PDF

From the package root, run the deterministic standard-library Python check:

```sh
python3 -I -B checks/verify_guards.py
```

Compare output with `evidence/verify_guards.log` (output is 100% deterministic):

```sh
python3 -I -B checks/verify_guards.py | diff -u evidence/verify_guards.log -
```

To rebuild `paper/guards.pdf` reproducibly with a local TeX Live / TinyTeX installation (strict mode: fails on any LaTeX warning or overfull box; set `PDFLATEX=/path/to/pdflatex` if not in `PATH`):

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

No claim of priority is made from local archive digests. Literature checks against open databases (arXiv, web indices, and cited primary sources) found no prior proof of the main parameterized counting and exact-volume hardness theorems, but an independent human specialist check in MathSciNet and zbMATH is recommended prior to journal submission.

## Lean sources and verification

The local proof sources in this package match the completed research04 integrated run. See the [included source digests](evidence/research04-summary.json) and [verification scope](VERIFICATION_SCOPE.md). To rebuild just this selection in a temporary output directory, run the following from the package root with Lake, Lean 4.36.0 and Python 3.11 or later. The first two commands fetch dependencies.

~~~
(cd lean && lake update && lake exe cache get && lake env sh check.sh)
~~~

All 10 local modules and the audit file compiled in isolation using the existing public dependency cache. The [fresh kernel replay](evidence/standalone-lean.log) passed with only standard Lean axioms. The [earlier verification summary](evidence/research04-summary.json) records a larger project build. A clean installation needs network access and space for Mathlib.
