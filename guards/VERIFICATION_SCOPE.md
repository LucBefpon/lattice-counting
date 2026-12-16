# Verification Scope: `lattice-guards`

This document records the exact boundary between the machine-checked Lean 4 theorem, written mathematical proofs in [paper/guards.pdf](paper/guards.pdf), and independent standard-library Python verification in [checks/verify_guards.py](checks/verify_guards.py).

## 1. Formally verified Lean 4 declaration

The Lean 4 formalization establishes the exact finite-difference lattice-count identity of **Theorem 3.1, equation (3.3)**. This standalone preprint package does not bundle compiled `.olean` objects or Mathlib sources.

### Target declaration

| Lean declaration | Type specification | Paper result covered | Transitive local modules |
| --- | --- | --- | --- |
| `Guards.solution` (`Guards/Recovery.lean`) | `Guards.statement` (`Guards/Statement.lean`) | **Theorem 3.1 eq. (3.3):** For all $n, k \in \mathbb{N}$, dilation $m > 0$, and decidable symmetric graph $G$ on $\operatorname{Fin} n$, the $k$-th forward difference $\Delta_z^k \mathrm{E}_{P_z}(m)\big|_{z=0}$ of the unreflected lattice counts (with $b = 0$, $L = k + 3$) equals $k! (-m(m+1))^k c_k(G)$. | `Guards.Statement`, `Guards.Geometry`, `Guards.Width`, `Guards.Fibres`, `Guards.Recovery`, `Ridge.Statement`, `Ridge.Difference`, `Extra.CliqueLower` (and its clique-enumeration helper modules). |

### Archived replay evidence

- **Toolchain:** `leanprover/lean4:v4.36.0` (`arm64-apple-darwin24.6.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Release).
- **Axioms:** The audit uses only the standard Lean axioms `propext`, `Quot.sound`, and `Classical.choice`. Zero `sorry`, zero `native_decide`, zero unsafe or partial dependencies.
- **Complete archived receipt (`research02`):** `Guards.solution : Guards.statement` passed full cold Lean 4.36.0 fresh kernel replay, isolated literal statement matching against `Guards.Statement`, `nanoda`, `lean4lean`, `leanchecker-paranoid`, and `leanchecker`, recorded in a complete consolidated `receipt.json` (export SHA-256 `5ee50295695556718d731f3af04cb1a0f00c087ba5560c4f5c81b501e3f840ce`).
- **Subsequent replay (`research03`):** All 5 `Guards/*` modules matched identically by SHA-256 and passed cold Lean 4.36.0 replay, isolated literal statement audit, `nanoda`, `lean4lean`, `leanchecker-paranoid`, and `leanchecker` in `research03` + `continuation.log` (export SHA-256 `e0d4215b34f1aec86d8a24227e8e255808c6b052dd4c69c00e4ee2a53210ae97`).

### Standalone check

The [standalone log](evidence/standalone-lean.log) records a fresh replay of [Audit.lean](lean/Audit.lean) with the local proof modules compiled from source. The run reused Mathlib dependencies. The numerical log and PDF also reproduced byte for byte on the review machine.

## 2. Paper-only theorems and arguments (not formalized in Lean)

The Lean theorem is strictly about finite integer lattice counts in unreflected coordinates. All geometric, continuous, single-query unary, V-polytope, Ehrhart-transfer, and complexity-theoretic results in [paper/guards.pdf](paper/guards.pdf) are written mathematical proofs:

- **Coordinate reflection into packing form** ($Y \mapsto U - Y$, §2) and full-dimensionality.
- **Real vertex integrality:** Lemma 2.2 (integral heights), Lemma 2.3 (generation by integral affine endpoints), and integrality of $P_z$ / $B P_{1/B}$ (§§2–3).
- **Proposition 1.2 (`prop:membership`):** Membership of support-$\le 4$ unary H-counting in $\#\mathrm{W}[1]$, establishing $\#\mathrm{W}[1]$-completeness.
- **Theorem 3.1 eq. (3.2) & Corollary 3.2 (`cor:hbinary`):** Continuous 4D/$2k$-D volume identity $[z^k]\operatorname{vol}_{2k}(P_z) = (-1)^k c_k$ and single binary volume query.
- **Theorem 4.1 (`thm:unary`) & Lemma 4.2 (`lem:tune`):** Single unary lattice-count metric reduction in dimension $2k$ (including prime-search bound, quadratic-band convex functions, inclined rows, CRT cancellation, and continuous strip integrality on $[s, s+1]$).
- **Theorem 5.1 (`thm:v`), Lemmas 5.2–5.3, & Corollary 5.4 (`cor:vquery`):** Integral V-polytope motion $K_t$ in dimension $2k$ (vertex exposure, polar face-lattice invariance, leading determinant $[t^k](d!\operatorname{vol}_d(K_t)) = 2^k c_k$, and $k+1$ unary / 1 binary volume queries).
- **Section 6 (`sec:coeff`, Lemmas 6.1–6.2):** Transfers from volume to every nonconstant $h_q^*$ ($d = 2k$, support 4) and every nonconstant $e_q$ ($d = 2k+2$, support 5) via Eulerian dilation and prism-pyramid constructions, plus all polynomial bit-length and unary resource bounds.

## 3. Independent computational checks

Run from the package root (Python 3 standard library only, 100% deterministic):

```sh
python3 -I -B checks/verify_guards.py
```

The reference output is saved in [evidence/verify_guards.log](evidence/verify_guards.log). It independently verifies:
- exact rational 2D single-block vertex integrality at $z = 0, 1, 2$ ($k = 2, n = 3$);
- Theorem 3.1 eq. (3.3) lattice-count forward differences at dilations $m = 1, 2$, eq. (3.2) exact 4D volume polynomial, and Corollary 3.2 binary decoding across $c_2 \in \{0, 1, 2, 3\}$;
- Theorem 4.1 single unary query slice-by-slice for $k = 2, n = 3$ ($q_1 = 11$, $c_2 \in \{0, 1, 2, 3\}$) and for $k = 3, n = 3$ (two primes $q_1 = 11, q_2 = 13$, product-modulus CRT tuning on $P_3$ and $K_3$), together with negative controls verifying that omitting the inclined rows breaks recovery;
- Theorem 5.1 & Lemma 5.2 via a 100% exact rational 4D beneath-beyond convex hull for $k = 2$, $n \in \{2, 3\}$ across all edge counts (18 exact 4D hulls): every listed point is a vertex, the labeled facet lattice is identical across $t \in \{1, 2, 3\}/1000$, and $[t^2](4!\operatorname{vol}_4(K_t)) = 4 c_2$;
- Section 6 Eulerian $h_q^*$ leading multipliers ($d = 2 \dots 8$) and Lemma 6.2 prism-pyramid nonvanishing ($d = 2 \dots 10$).

These finite checks are independent diagnostics and are not used in any proof.

## 4. Open questions and pre-submission notes

- **Open mathematical questions noted in §7:** Whether a *single* unary query suffices for exact V-polytope volume in dimension $2k$ (Theorem 1.1 currently uses $k+1$ unary calls or 1 binary call), and the parameterized complexity of deterministic relative $(1+\varepsilon)$-approximation for arbitrary dense polytope descriptions (Nadja Betzler's approximate half in Dagstuhl 09511).
- **Specialist priority check:** Open web and arXiv audits found no prior parameterized $\#\mathrm{W}[1]$-completeness proof for exact unary lattice counting or exact H-/V-volume of integral polytopes in dimension $2k$, but an independent specialist check in MathSciNet and zbMATH is recommended prior to journal submission.
