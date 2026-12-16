# Verification Scope: `lattice-four-reversals`

This document records the exact boundary between machine-checked Lean 4 theorems, written mathematical proofs in [paper/four.pdf](paper/four.pdf), and independent standard-library Python verification in [checks/verify_four.py](checks/verify_four.py).

## 1. Formally verified Lean 4 declarations

The Lean 4 formalization comprises **20 modules** under `lean/Four/` (`Statement`, `Classification`, `Basic`, `Faces`, `Rows`, `Columns`, `Balance`, `Candidates`, `Unique`, `Active`, `Division`, `Link`, `Rectangle`, `Crossing`, `Result`, `Gluing`, `Frobenius`, `Box`, `Single`, `Complete`). This standalone preprint package does not bundle compiled `.olean` objects or Mathlib sources.

### Target declarations

| Lean declaration | Type specification | Paper results covered | Hypotheses / nuances |
| --- | --- | --- | --- |
| `Four.solution` (`Four/Result.lean`) | `Four.statement` (`Four/Statement.lean`) | **Theorem 2.1** (`Four.local_result`, local obstruction at a pseudo-Frobenius gap without two-coordinate trades) and **Theorem 1.3** (`Four.pairwise_result`, $g_1 > g_0$ for pairwise coprime 4-tuples, redundant entries allowed) | `Four.local_result` holds for any `∀ i, 0 < a i` (even without `gcd = 1`). `Four.pairwise_result` takes a supplied Frobenius number `f` (`¬ InS a f` and `∀ t > f, InS a t`) and constructs `g > f` with `One a g` and `∀ t > g, ¬ One a t`. |
| `Four.complete` (`Four/Complete.lean`) | `Four.classification` (`Four/Classification.lean`) | **Proposition 5.3** (`Four.force_gluing`), **Lemma 6.1**, Delorme's gluing Frobenius formula (`Four.Gluing.frobenius_eq`), `Four.Gluing.unique_eq`, and **Theorem 1.1** ($g_0 > g_1$ gluing classification and exact discrepancy formula $g_0 - g_1 = PQ - Pu_{\alpha,\beta}(Q) - Qu_{\gamma,\delta}(P)$) | Assumes supplied `f` (last gap) and `g` (last unique amount); gluing witness uses canonical expressions $0 \le u < B$, $0 \le w < D$, with `Four.contribution A B u v := if v < A then max (A*u) (B*v) else A*B` matching $u_{A,B}$. |

### Verification evidence

The 20 source modules were also compiled separately from the other papers. A [fresh Lean kernel replay](evidence/standalone-lean.log) of the standalone audit passed. Both target declarations depend only on the three standard axioms listed below.

The integrated research04 build passed fresh Lean 4.36.0 kernel replay, separate type comparisons, 14 negative controls and export checks by Nanoda, Lean4Lean, leanchecker-paranoid and leanchecker. This run covered many papers. All 20 sources for this paper matched its SHA-256 manifest and all 255 recorded artifact hashes were checked. See the [selected metadata](evidence/research04-summary.json). The only axioms were propext, Classical.choice and Quot.sound.

The [standalone audit](lean/Audit.lean) checks both types and prints their axiom dependencies. The included script rebuilds the 20 sources and replays the audit with its imports. It does not run the integrated export checks.

## 2. Paper-only theorems and arguments (not formalized in Lean)

The following results in [paper/four.pdf](paper/four.pdf) rely exclusively on written mathematical proofs (cross-checked computationally by [checks/verify_four.py](checks/verify_four.py)):

- **Existence of $g_0$ and $g_1$ from $\gcd(a_1, \dots, a_h) = 1$** (§1 elementary residue and shift argument).
- **Theorem 1.2 (`thm:extremal`):** Sharp maximum discrepancy $N^2 - 13N + 6$ ($N = \lfloor M/3 \rfloor$) over primitive irredundant quadruples with entries $\le M$ ($M \ge 39$), uniqueness of $(2N-2, 2N, 3N-3, 3N)$, nonexistence for $M < 39$, and minimum least entry $10$ attained at $(10, 15, 32, 48)$ (§6).
- **Proposition 6.2 (`prop:initial`):** Exact formulas $g_0 = PQ + P + Q$ and $g_j = 7P + (6j+1)Q$ ($1 \le j \le J$) for $(2P, 3P, 2Q, 3Q)$ with coprime $Q > P > 6J + 1$ (§6.1).
- **Theorem 7.1 (`thm:frequency`) & Remark 7.2 (`rem:preasymptotic`):** Asymptotic reversal count $R(M) \sim C M^{8/3}$ with explicit constant $C = \frac{27}{128\zeta(2)^3}(9\cdot 2^{-2/3} + \frac{3}{2}B(\frac13,\frac13)) = 0.645461113124\ldots$ and numerical illustrations of finite cutoffs (§7).
- **Theorem 1.4 (`thm:index`):** Exact values $f_{\mathrm{pair}}(4) = 1$ and $f_{\mathrm{pair}}(h) = 0$ ($h \ge 5$) with unbounded discrepancy at fixed least generator $m$ (§§8–9, using `Four.pairwise_result` for $f_{\mathrm{pair}}(4) \ge 1$).

## 3. Independent computational checks

Run from the package root (Python 3 standard library only, 100% deterministic):

```sh
python3 -I -B checks/verify_four.py
```

The reference output is saved in [evidence/verify_four.log](evidence/verify_four.log). It independently tests:
- 16 explicit boundary and literature cases (including $1$'s, repeated entries, multiple gluing partitions, and $(10,15,32,48)$, $(24,26,36,39)$, $(28,30,105,168)$);
- all 112,469 primitive weakly increasing 4-tuples in $[1, 40]$ via certified DP;
- all 98,656 primitive irredundant 4-tuples in $[2, 52]$ (13,782 pairwise coprime with zero $g_0 > g_1$, unique extremizer verified for $M = 39 \dots 52$);
- all 4,142 irredundant reversal gluings up to $M = 150$ (sharp bound and unique extremizer for every $M \in [39, 150]$, minimum least entry $10$);
- Theorem 2.1 on 501 non-maximal pseudo-Frobenius numbers ($f < F$);
- Proposition 6.2 for $J = 1 \dots 4$ at $P = 6J + 2$ together with sharp failure at $P = 6J + 1$;
- Theorem 7.1's constant $C$ via exact importance-sampled 4D Monte Carlo, 8D truncated-box lattice counts ($H = 10, 14, 18$), and pre-asymptotic survival fractions;
- both Section 8.2 tables entry-by-entry plus toy DP checks, and Section 9 for $h = 6 \dots 20$ plus toy DP for $h = 6 \dots 9$.

These finite checks are independent diagnostics and are not used in any proof.

## 4. Open questions and pre-submission recommendations

- **Specialist priority check:** Open web/arXiv checks found no prior proof of Theorems 1.1–1.4, 2.1, or 7.1, but an independent specialist check in MathSciNet and zbMATH (especially citations of Shallit–Stankewicz 2011 `MR2774060` and Gotti–Gotti 2020) is recommended prior to journal submission.
- **Scope of this version.** This package presents the shorter, reviewed manuscript. A longer working draft also studies the distribution of discrepancies and the smallest possible least generator for five or more generators. Those extensions require separate review and are outside this package.
