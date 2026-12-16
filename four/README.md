# When the largest gap exceeds the last unique representation

**A classification for four generators and sharp extremal bounds**
Standalone preprint package · 15 December 2026

[Read the paper](paper/four.pdf) · [LaTeX source](paper/four.tex) · [Verification scope](VERIFICATION_SCOPE.md) · [Verification script](checks/verify_four.py) · [Check log](evidence/verify_four.log)

## Summary

For a primitive list of positive integers $a = (a_1, \ldots, a_h)$, let $g_j$ denote the largest integer having *exactly* $j$ nonnegative integer representations by $a$, when that level occurs. In particular $g_0 = F$ is the Frobenius number and $g_1$ is the largest uniquely representable amount. Answering the structural, extremal, enumerative, and pairwise-coprime questions for four-generator reversals $g_0 > g_1$, this paper establishes:

- **Complete classification (Theorem 1.1):** For four positive integers with $\gcd = 1$ (redundant or repeated entries allowed), $g_0 > g_1$ holds if and only if some partition into two pairs $(P\alpha, P\beta, Q\gamma, Q\delta)$ is a gluing ($Q \in \langle \alpha, \beta \rangle$, $P \in \langle \gamma, \delta \rangle$) satisfying $u_{\alpha,\beta}(Q)/Q + u_{\gamma,\delta}(P)/P < 1$, with exact discrepancy $g_0 - g_1 = PQ - Pu_{\alpha,\beta}(Q) - Qu_{\gamma,\delta}(P)$ in every gluing. The key ingredient is a local obstruction theorem at any pseudo-Frobenius gap without two-coordinate trades (Theorem 2.1).
- **Sharp extremal bound (Theorem 1.2 & Proposition 6.2):** Over all primitive irredundant quadruples with entries at most $M \ge 39$, the maximum of $g_0 - g_1$ is $N^2 - 13N + 6$ ($N = \lfloor M/3 \rfloor$), uniquely attained up to order by $(2N-2, 2N, 3N-3, 3N)$; no irredundant reversal exists for $M < 39$, and the minimum least entry is $10$ at $(10, 15, 32, 48)$. Moreover, $(2P, 3P, 2Q, 3Q)$ with coprime $Q > P > 6J + 1$ simultaneously gives unbounded $g_0 - g_j$ for $1 \le j \le J$ at fixed least generator.
- **Asymptotic count (Theorem 7.1):** The number $R(M)$ of strictly increasing irredundant primitive quadruples with maximum at most $M$ and $g_0 > g_1$ satisfies $R(M) \sim C M^{8/3}$ with $C = \frac{27}{128\zeta(2)^3}(9\cdot 2^{-2/3} + \frac{3}{2}B(\frac13,\frac13)) = 0.645461113124\ldots$. Remark 7.2 illustrates finite cutoffs numerically.
- **Pairwise coprime threshold (Theorems 1.3 & 1.4):** For any four pairwise coprime positive integers, $g_1 > g_0$ always holds (even with redundant entries). Among pairwise coprime irredundant lists, the least reversal index satisfies $f_{\mathrm{pair}}(4) = 1$ and $f_{\mathrm{pair}}(h) = 0$ for every $h \ge 5$, with unbounded gap at fixed least generator $m$.

All proofs are completely self-contained and independent of the three-generator companion preprint `reversals-v1` ($f(3)=14$, $f_{\mathrm{pair}}(3)=29$).

## Verification scope

| Component | Scope | Reference |
| --- | --- | --- |
| Lean 4.36.0 | Theorems 1.1, 1.3, 2.1 and Proposition 5.3 under the stated hypotheses | [20 source modules](lean/Four/), [audit](lean/Audit.lean), [verification scope](VERIFICATION_SCOPE.md) |
| Standalone Python audit | Exhaustive DP over $[1,40]$ (112,469 tuples) & irredundant $[2,52]$ (98,656 tuples), all 4,142 reversals $\le 150$, 501 non-maximal pseudo-Frobenius gaps, Prop. 6.2 boundary/sharpness, 4D MC & 8D lattice checks for $C$, Section 8.2 tables, and Section 9 ($h = 6 \dots 20$). | [checks/verify_four.py](checks/verify_four.py), [evidence/verify_four.log](evidence/verify_four.log) |
| Written proofs | Existence of $g_0, g_1$, Theorem 1.2, Proposition 6.2, Theorem 7.1 and Theorem 1.4 (§§8–9). | [paper/four.tex](paper/four.tex), [paper/four.pdf](paper/four.pdf) |

## Reproducing the checks and building the PDF

To reproduce the Lean check with the pinned Mathlib version, use Lean 4.36.0, Lake and Python 3.11 or later. Run from the package root.

~~~
(cd lean && lake update && lake exe cache get && lake env sh check.sh)
~~~

The checker builds in a temporary directory. The dependency download can require substantial disk space. The prior integrated check is summarized in [the verification record](evidence/research04-summary.json).

From the package root, run the deterministic standard-library Python check:

```sh
python3 -I -B checks/verify_four.py
```

Compare output with `evidence/verify_four.log` (output is 100% deterministic):

```sh
python3 -I -B checks/verify_four.py | diff -u evidence/verify_four.log -
```

To rebuild `paper/four.pdf` reproducibly with a local TeX Live / TinyTeX installation (strict mode: fails on any LaTeX warning or overfull box; set `PDFLATEX=/path/to/pdflatex` if not in `PATH`):

```sh
sh paper/build.sh
```

To verify file integrity before rebuilding:

```sh
shasum -a 256 -c SHA256SUMS
```

(A different local TeX distribution may produce slightly different PDF bytes.)

## Provenance and disclosure

This is an AI-assisted standalone preprint package prepared for independent review and has not undergone independent human peer review. The project maintainer initiated and directed the investigation; AI assistants and automated proof tools contributed to the mathematics, Lean formalization, testing, independent refereeing, and writing. The manuscript identifies the public repository by its account name.

No claim of priority is made from local archive digests. Literature checks against open databases (arXiv, web indices, and cited primary sources) found no prior proof of the main theorems, but an independent human specialist check in MathSciNet and zbMATH is recommended prior to journal submission.
