# Verification Scope: `lattice-sparse`

This document records the exact boundary between machine-checked Lean 4 theorems, written mathematical proofs in [paper/sparse.pdf](paper/sparse.pdf), and independent standard-library Python verification in [checks/verify_sparse.py](checks/verify_sparse.py).

## 1. Formally verified Lean 4 declarations

Three arithmetic building blocks of [paper/sparse.pdf](paper/sparse.pdf) are formalized in Lean 4. This standalone preprint package does not bundle compiled `.olean` objects or Mathlib sources.

### Target declarations

| Lean module / declaration | Specification / theorems | Paper results covered | Hypotheses / nuances |
| --- | --- | --- | --- |
| `Lookup.solution` (`Lookup/Reciprocity.lean`) | `Lookup.statement` (`Lookup/Statement.lean`) | **Lemma 6.2 (`lem:recip`):** Exact finite rational reciprocity for shifted Dedekind sums $\mathcal{R}(a, b; x, y)$ for all coprime positive $a, b$ and rational shifts $x, y$. | Transitive modules: `Lookup.{Statement,Grid,Periodic,Thresholds,Reciprocity}`. Verified with **isolated literal statement match** against `Lookup.Statement`. |
| `Upper.Sparse` (`Upper/Sparse.lean`) | `rep_bounds`, `terminal`, `correction`, `programmed_mod`, `anchor`, `filter` | **Section 6–7 modular normalization:** Continued-fraction residues modulo $N^2 W$ (Lemma 6.1), divisibility $W \mid d$ and $NW \mid L$, removal of the additive constant $W \mid H_0$, and mod-$W$ extraction `A(z) ≡ -G F(z) (mod W)`. | **Important scope boundary:** `Upper.Sparse.filter` explicitly takes the exact counting profile (`profile : count = H + programmed W wave ts`) and the interpolation identity (`interp : target wave ts = G * F`) as hypotheses. Audited in the verified target list (not an isolated reader statement). |
| `Upper.Compression` (`Upper/Compression.lean`) | `scalar_iff`, `pack`, `determinant`, `coprime`, `slack`, `fibres` | **Section 4 & Section 8:** Equivalence of two packed rows $s \cdot x = S, r \cdot x = J$ to $(Ts + tr) \cdot x = TS + tJ$ under size bounds (Lemma 4.1), pairwise coprimality under determinant and stripped-gcd hypotheses, and the right-simplex fibre-count congruence modulo $M$ (Corollary 1.3 part 1). | Takes stripped-gcd and residue conditions as hypotheses. Audited in the verified target list (not an isolated reader statement). |

### Archived replay evidence

- **Toolchain:** `leanprover/lean4:v4.36.0` (`arm64-apple-darwin24.6.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Release).
- **Axioms:** The audit uses only the standard Lean axioms `propext`, `Quot.sound`, and `Classical.choice`. Zero `sorry`, zero `native_decide`, zero unsafe or partial dependencies.
- **Complete archived receipt (`research02`):** `Lookup.solution : Lookup.statement`, all six `Upper.Sparse.*` theorems, and all six `Upper.Compression.*` theorems passed full cold Lean 4.36.0 fresh kernel replay, `nanoda`, `lean4lean`, `leanchecker-paranoid`, and `leanchecker`, recorded in a complete consolidated `receipt.json` (export SHA-256 `5ee50295695556718d731f3af04cb1a0f00c087ba5560c4f5c81b501e3f840ce`), with an isolated literal statement match for `Lookup.solution`.
- **Subsequent replay (`research03`):** All corresponding modules matched identically by SHA-256 and passed cold Lean 4.36.0 replay, `nanoda`, `lean4lean`, `leanchecker-paranoid`, and `leanchecker` in `research03` + `continuation.log` (export SHA-256 `e0d4215b34f1aec86d8a24227e8e255808c6b052dd4c69c00e4ee2a53210ae97`).

### Standalone check

The [standalone log](evidence/standalone-lean.log) records a fresh replay of [Audit.lean](lean/Audit.lean) with the local proof modules compiled from source. The run reused Mathlib dependencies. The numerical log and PDF also reproduced byte for byte on the review machine.

## 2. Paper-only theorems and arguments (not formalized in Lean)

The following components of [paper/sparse.pdf](paper/sparse.pdf) rely on written mathematical proofs (cross-checked computationally by [checks/verify_sparse.py](checks/verify_sparse.py)):

- **Lemma 5.1 (`lem:interp`):** Sparse periodic interval-table quadratic Lagrange interpolation via second-difference inversion of $\mathcal{B}$ and mean correction at frequency $1/E$.
- **Lemma 6.3 (`lem:chain`) and Section 7 (`sec:prefix`):** Alternating reciprocity along the continued fraction, the prefix-sum formula eq. (7.2), and the three-weight counting identity $A(z) = H_0 - \Phi(x)$ eq. (7.3) completing Lemma 2.1.
- **Section 3 (`sec:constraints`):** Single-congruence CRT encoding of arbitrary finite binary CSPs (including $k$-cliques) and signed binary list $k$-SUM with repetitions, together with the three-coordinate factor assembly eq. (3.4).
- **Theorem 1.1 (`thm:main`) & Corollary 1.2 (`cor:al`):** End-to-end parameter construction, bit-length bounds, irredundancy, $(1+\eta)$-closeness, Aardal–Lenstra decomposition $a_i = M p_i + N r_i$, and $\#\mathsf{W}[1]$-hardness implications.
- **Corollary 1.3 (`cor:simp`, §8):** The full $3k+2$ coprime right-simplex reduction (beyond the fibre congruence in `Upper.Compression.fibres`) and the $3k+3$ irredundant close-weight right-simplex lift.

## 3. Independent computational checks

Run from the package root (Python 3 standard library only, 100% deterministic):

```sh
python3 -I -B checks/verify_sparse.py
```

The reference output is saved in [evidence/verify_sparse.log](evidence/verify_sparse.log). It independently verifies:
- Lemma 6.2 finite shifted Dedekind reciprocity across 195 exact rational cases including $bx + ay \in \mathbb{Z}$ ties;
- the complete end-to-end Lemma 2.1 construction (Lemmas 5.1, 6.1, 6.3 and eq. (7.3)) on signed multi-table functions for $q = 5$ ($W = 8{,}820{,}001$, producing a 1,459-bit weight $b$) and composite $q = 9$ ($W = 287{,}424{,}289$, producing a 1,509-bit weight $b$, subperiods $3$ and $9$), checking every residue via an independent $O(N \log b)$ residue-split Euclidean floor-sum 3-coin counter cross-checked against brute force;
- Section 3.1 CRT pair-constraint encoding on $k = 2, 3$ clique instances and Section 3.2 signed binary list $k$-SUM with negative and repeated entries;
- Lemma 4.1 compression (7 pairwise-coprime $(1+\eta)$-close weights, exact solution match) and Corollary 1.2 Aardal–Lenstra decomposition ($\delta = 1/2$);
- both Section 8 Corollary 1.3 right-simplex conversions across 3 test instances by exact lattice enumeration.

These finite checks do not enumerate the full solution set of a large output equation and are not used in any proof.

## 4. Open questions and pre-submission notes

- **Open mathematical questions:** Whether the linear dimension $3k+1$ for single-equation pairwise-coprime denumerant hardness from binary CSPs / $k$-cliques can be lowered further (e.g., toward $2k + O(1)$), and whether any fixed-parameter tractability holds under intermediate restrictions between pairwise-coprime rational capacities (hard here) and integral right simplices at $B = \operatorname{lcm}(a)$ (polynomial time).
- **Specialist priority check:** Open web and arXiv audits (including Tang–Xin–Zhang `arXiv:2607.11477` and Dadush et al. `arXiv:2610.19200`) found no prior linear-dimension $\#\mathsf{W}[1]$-hardness reduction for pairwise-coprime close-weight or Aardal–Lenstra denumerants, but an independent human specialist check in MathSciNet and zbMATH is recommended prior to journal submission.
