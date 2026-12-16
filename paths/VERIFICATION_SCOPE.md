# Verification Scope: `lattice-paths-quadratic`

This guide distinguishes machine-checked Lean 4 theorems ([lean/PathSum/](lean/PathSum/) and [evidence/research06_paths_evidence.json](evidence/research06_paths_evidence.json)), written mathematical proofs ([paper/paths.pdf](paper/paths.pdf)), and deterministic standard-library Python checks ([checks/verify_paths.py](checks/verify_paths.py), [evidence/verify_paths.log](evidence/verify_paths.log)).

---

See [the standalone replay](evidence/standalone-lean.log) for the 11 local modules and six target statements.

## A. Lean 4 Formalization (`research06`) vs. Unformalized Sections

### Archived `research06` replay evidence

- **Toolchain:** `leanprover/lean4:v4.36.0` (`Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`), recorded in [lean/lean-toolchain](lean/lean-toolchain).
- **Module inventory:** 11 Lean source files in [lean/PathSum/](lean/PathSum/) (`Approx`, `Choice`, `Core`, `Cycle`, `Divisor`, `Marks`, `Pack`, `Residues`, `Source`, `Split`, `Statement`), totaling 201 declarations and 141 theorems. Every file's SHA-256 matches the archived `research06` digest byte-for-byte, and every per-module build log is empty (`e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`).
- **Axioms:** Strictly the three standard Lean axioms `Classical.choice`, `Quot.sound`, and `propext`. The six proof targets use only the three listed axioms.
- **Independent checkers (all PASS in `research06`):**
  - Fresh kernel replay (`leanchecker --fresh`): `replaying Study.Release with --fresh`
  - `leanchecker`: `Lean default kernel accepts the solution`
  - `leanchecker-paranoid`: `Lean default kernel accepts the solution`
  - `nanoda`: `Checked 52526 declarations with no errors`
  - `lean4lean`: `checked 50431 declarations`
- **Isolated vs. comparison statement match:** All 6 `PathSum` specifications exported from the isolated reader modules (`PathSum.Statement`, `PathSum.Source`, `isolated_sha256`: `695af6d707b024d6e5046ee2448e324c91e02db61242a708086b176dfe856706`) match the full proof export (`export_sha256`: `217408fd2c009dd707f52b593e02e69dc0c52c9e21465acdbf4cfc79af3e62ac`) identically. Full digests appear in [evidence/research06_paths_evidence.json](evidence/research06_paths_evidence.json).

### Verified `PathSum` statement targets (6)

| Lean Theorem | Literal Specification (`PathSum.Statement` / `PathSum.Source`) | Paper Result Covered | Exact Scope & Caveats |
| --- | --- | --- | --- |
| `PathSum.subsets` | `subsetLaw`: `Record w T b C l r q h D e → Nonempty ({s : Finset (Fin n) // ∑ i ∈ s, w i = T} ≃ {s : Finset (Label n) // good C l r h s})` | Lemma 2.1 (`lem:markers`) + Lemma 2.2 (`lem:orient`) approximation/orientation test | Conditional on a supplied `Record`; does not construct `Record` from $(w, T, l, r)$. |
| `PathSum.residues` | `residueLaw`: `Frame b C q h → Nonempty ({s : Finset ι // good C l r h s} ≃ {t : ℕ // oriented b C l r t})` | Lemma 2.2 (`lem:orient`) CRT bijection with eq. (2.3) | Conditional on `Frame`; does not formalize the unoriented factor-of-2 count. |
| `PathSum.split` | `splitLaw`: `basic b C l r → Nonempty ({t : ℕ // oriented b C l r t} ≃ {v : Quad // core b C l r v})` | Lemma 3.1 (`lem:product`) | Pure set-theoretic bijection; runtime bounds for forward/reverse maps are proved on paper. |
| `PathSum.path_exact` | `pathLaw`: `basic b C l r → b < A → C^2 < A → Nonempty ({t : ℕ // oriented b C l r t} ≃ {v : Quad // path (l*A) 1 (r*A) (A*C+b) v})` | Theorem 1.1 (`thm:four`) single-row collapse | Does not formalize the one-input choice $A = 2^{2t}$ and $\operatorname{bits}(AC+b) = 3t$. |
| `PathSum.encoding` | `encodingLaw`: `Record w T b C l r q h D e → b < A → C^2 < A → Nonempty ({s : Finset (Fin n) // ∑ i ∈ s, w i = T} ≃ {v : Quad // path (l*A) 1 (r*A) (A*C+b) v})` | End-to-end subset-sum to 4-vertex path bijection (Section 10.1) | Proves `Nonempty (_ ≃ _)` (existential equivalence in `Prop`) given `Record` and $b, C^2 < A$; does not formalize computable Levin inversion or complexity classes. |
| `PathSum.cycle_exact` | `cycleLaw`: `basic b C 1 3 → C < b → Nonempty ({t : ℕ // oriented b C 1 3 t} ≃ {v : Quad // cycle b C v})` | Section 6.3 $K_{2,2}$ variable shear ($s = t = 1$) before row combination | Covers the two-equation system $U' + 3V' + 4Z = C$, $U' + F' + V' + Z = b$ only; does not combine them via Lemma 6.2 (`lem:rows`) or treat general $K_{s+1,t+1}$. |

Seven additional supporting theorems in `PathSum` were also audited in the `research06` `further` target list: `PathSum.forced_factors`, `PathSum.row_iff`, `PathSum.exact_mod`, `PathSum.retrieve`, `PathSum.accumulated`, `PathSum.exactly_one`, and `PathSum.direction`.

### Paper-only theorems and arguments (not formalized in Lean)

All remaining results in [paper/paths.pdf](paper/paths.pdf) rely on written mathematical proofs (corroborated finitely by [checks/verify_paths.py](checks/verify_paths.py)):

- **Section 2:** Base-10 parsimonious circuit/3SAT-to-subset-sum reduction; existence, explicit construction, and polynomial bit-length bounds for the arithmetic `Record` in Lemma 2.2 (`lem:orient`), plus the unoriented factor-of-2 count.
- **Section 3:** One-input bit-length convention ($\operatorname{bits}(N) = 3t$, $A = 2^{2t}$) in Theorem 1.1 (`thm:four`) and complexity-class statements ($\mathsf{NP}$-completeness, $\mathsf{\#P}$-completeness, deterministic Levin invertibility).
- **Section 4:** Narrow four-vertex reduction (§4.1), Lemma 4.1 (`lem:one`), and pairwise-coprime five-vertex reduction (§4.2) completing Theorem 1.2 (`thm:close`).
- **Section 5:** Positive rank-one $2 \times 2$ integral matrix corollary (including $X_{12} \le N^2$ membership and one-input convention).
- **Section 6:** Lemma 6.2 (`lem:rows`), star polynomial-time decision via Lenstra's theorem, incomplete non-star bipartite role/multiplier construction (§6.2), general complete bipartite graphs $K_{s+1,t+1}$ and single-row combination (§6.3), completing Theorem 6.1 (`thm:graph`) and its bilinear matrix corollary.
- **Section 7:** Counting vs. decision remarks on stars, relative-approximation / FPRAS hardness implications ($\mathsf{P}=\mathsf{NP}$ and $\mathsf{RP}=\mathsf{NP}$), and the fixed-$F$ obstruction for coprime $P_4$.
- **Section 8:** Zero-error randomized (Las Vegas) pairwise-coprime arithmetic-progression $d=4$ reduction (Theorem 8.1, `thm:primepath`), Huxley short-interval prime density bound, AKS primality testing, and expected polynomial bit-cost analysis.
- **Section 9:** Deterministic reductions from interval divisors $D(n; l, h)$ and integer factorization to pairwise-coprime close-weight $d=4$ paths (Theorem 9.1, `thm:pathdivisor`): prefix counts, binary-search factoring, dyadic close-prime sieving, residue-class splitting, and two-row combination.

---

## B. Deterministic vs. Zero-Error Randomized (Las Vegas) Matrix

| Result | Problem / Support | Complexity Class | Reduction Model | Parameter $P$ | Reverse Witness Recovery | Lean Formalized? |
| --- | --- | --- | --- | --- | --- | --- |
| Theorem 1.1 (`thm:four`) | $P_4$ with $(A,1,3A)$, incl. 1-input $\operatorname{bits}(N)=3t, A=2^{2t}$ | $\mathsf{NP}$-complete / $\mathsf{\#P}$-complete | **Deterministic** poly-time parsimonious (Levin bijection) | N/A | Det. poly-time (from source) | Core bijection given `Record` (`PathSum.encoding`); not record construction or $3t$ length |
| Theorem 1.2 (`thm:close`, $d=4$) | $P_4$, odd, $(1+1/P)$-close, $\gcd(c_i,N)=1$, $\gcd(c_1,c_3)=A$ | $\mathsf{NP}$-complete / $\mathsf{\#P}$-complete | **Deterministic** poly-time parsimonious (Levin bijection) | Binary | Det. poly-time (from source) | No |
| Theorem 1.2 (`thm:close`, $d=5$) | $P_5$, odd, $(1+1/P)$-close, **pairwise coprime** with $N$ | $\mathsf{NP}$-complete / $\mathsf{\#P}$-complete | **Deterministic** poly-time parsimonious (Levin bijection) | Binary | Det. poly-time (from source) | No |
| Section 5 Corollary | Rank-one positive $2\times 2$ integer matrices, $AX_{11}+X_{21}+3AX_{22}=N$ | $\mathsf{NP}$-complete / $\mathsf{\#P}$-complete | **Deterministic** poly-time parsimonious (Levin bijection) | N/A | Det. poly-time (from source) | No |
| Theorem 6.1 (`thm:graph`, star) | Fixed star $K_{1,r}$ | **Decision in $\mathsf{P}$** (Lenstra); **counting** $\ge \tau(N)$ | Deterministic poly-time algorithm (decision only) | N/A | N/A | No |
| Theorem 6.1 (`thm:graph`, non-star $\ne P_4$) | Fixed connected simple bipartite graph, odd, close, pairwise coprime | $\mathsf{NP}$-complete / $\mathsf{\#P}$-complete | **Deterministic** poly-time parsimonious (Levin bijection) | Binary | Det. poly-time (from source) | Uncombined 2-row $K_{2,2}$ shear only (`PathSum.cycle_exact`) |
| Section 7 | Relative approx / FPRAS for non-star count | $\mathsf{P}=\mathsf{NP}$ / $\mathsf{RP}=\mathsf{NP}$ | Deterministic / Randomized self-reduction (one-sided error) | Binary | Verified SAT assignment | No |
| Theorem 8.1 (`thm:primepath`) | $P_4$, odd, close, **pairwise coprime**, AP $c_1 < c_3 < c_2$ | $\mathsf{NP}$-complete / $\mathsf{\#P}$-complete under ZPP reductions | **Zero-error randomized (Las Vegas)** expected poly-time parsimonious | Binary | Det. poly-time given prime list | No |
| Theorem 9.1 (`thm:pathdivisor`, 1) | Interval divisor count $D(n; l, h) \to$ coprime $P_4$ counting | $\le 4$ nonadaptive counting queries + signed addition | **Deterministic** poly-time Turing reduction | Binary | N/A | No |
| Theorem 9.1 (`thm:pathdivisor`, 2) | Integer factorization $\to$ coprime $P_4$ decision | $O(\log^2 n)$ adaptive decision queries | **Deterministic** poly-time Turing reduction | Binary | Prime factors | No |
| Theorem 9.1 (`thm:pathdivisor`, 3) | Interval divisor $D(n; l, h) \to$ disjoint union of coprime $P_4$ | Poly-size list of instances (nonadaptive disjunction for decision) | **Deterministic** poly-time bijective reduction | **Fixed or unary** | Det. poly-time per instance | No |

---

## C. Equation Solving vs. Optimization Boundary

- **Optimization is trivial:** For positive coefficients $c_e > 0$ on any graph $G$, minimizing the homogeneous squarefree quadratic form $\sum_{ij \in E(G)} c_{ij} x_i x_j$ over $\mathbb{Z}_{>0}^{V(G)}$ has the immediate global minimum $x = (1, \dots, 1)$.
- **Hardness is strictly for exact equations:** All $\mathsf{NP}$- and $\mathsf{\#P}$-completeness results in the paper concern *feasibility* and *solution counting* for the single equation $\sum_{ij \in E(G)} c_{ij} x_i x_j = N$ at a prescribed positive binary target $N$, with no auxiliary box bounds.
- **Decision vs. counting on stars:** On fixed stars $K_{1,r}$ (including $P_2$ and $P_3$), *decision* lies in $\mathsf{P}$ (absorbing the center variable into the leaves reduces existence to a positive linear Diophantine equation in $r$ variables, solved by Lenstra's theorem), whereas *counting* already recovers the full divisor function $\tau(N)$ at $d = 2$ ($x_1 x_2 = N$).

---

## D. Finite Computational Verification Scope

Run from the package root using only Python 3 standard-library exact integer and rational arithmetic:

```sh
python3 -I -B checks/verify_paths.py
python3 -I -B checks/verify_paths.py | diff -u evidence/verify_paths.log -
```

The deterministic reference output in [evidence/verify_paths.log](evidence/verify_paths.log) confirms all 7 suites with zero failures:

1. **Suite 1 (Section 2):** 13 `lem:markers` edge cases (including $n=0, 1$, $T=0, W$, equal weights, infeasible targets) and 6 base-10 3SAT-to-SubsetSum parsimony checks (unit clauses, Tseitin gates, repeated literals, max column sum $\le 6$).
2. **Suite 2 (Section 2.1):** 12 `lem:orient` instances (436 subsets tested exhaustively, max $\operatorname{bits}(b) = 328$), exact CRT root enumeration, and verification of every field in Lean's `PathSum.Frame` and `PathSum.Record`.
3. **Suite 3 (Sections 3 & 5):** Brute-force verification of both worked examples ($(C, b) = (32, 35)$ and $(22, 35)$), 7 synthetic brute-force $(b, C)$ pairs, and 6 end-to-end Theorem 1.1 + Section 5 rank-one $2 \times 2$ matrix encodings (max $\operatorname{bits}(N) = 450$, exact $\operatorname{bits}(N) = 3t$).
4. **Suite 4 (Section 4):** 4 brute-force `lem:one` checks, 16 narrow $d=4$ instances ($P$ up to $10^{12}$, max $\operatorname{bits}(N) = 3{,}766$), and 15 pairwise-coprime $d=5$ instances ($P$ up to $10^8$, max $\operatorname{bits}(N) = 2{,}231$).
5. **Suite 5 (Section 6):** Brute-force `lem:rows` check, exhaustive §6.2 verification across **all 2,290** labelled connected non-star incomplete bipartite graphs with $p + q \le 7$ (31 full end-to-end encodings), all 16 complete bipartite graphs $K_{s+1, t+1}$ ($1 \le s, t \le 4$), and 5 brute-force $K_{2,2}$ shear checks.
6. **Suite 6 (Section 8):** 7 end-to-end real-prime `thm:primepath` instances (fixed deterministic seed; 3,872 divisors of $BC$ checked, eq. (8.2) verified on every subset, arithmetic progression $c_1 + c_2 = 2c_3$ and pairwise coprimality confirmed, max $\operatorname{bits}(N) = 11{,}467$).
7. **Suite 7 (Section 9):** 325 prefix counts and 2,925 subinterval differences ($n \le 25$); 650 factoring queries (odd $3 \le n \le 51$) and 83 complete binary-search factorizations (up to 1001); and **6,924** arbitrary-interval disjoint-union instances across 14 edge cases ($P \in \{1, 2, 5\}$, max $\operatorname{bits}(N) = 40{,}429$).

These checks are finite corroborations: they test small and moderate instances (and verify exact algebraic identities and parameter bounds on larger encoded targets), do not enumerate full solution sets of large output equations, and are not used as logical premises in any proof.

---

## E. Explicit Limitations and Open Problems

1. **Deterministic pairwise-coprime four-vertex paths:** As shown in Section 7, when $\gcd(c_1, c_3) = 1$ and $N - c_2 \le c_1 c_3$, any fixed middle product $F$ permits at most one positive pair $(U, V)$, obstructing fixed-$F$ encodings. Section 8 overcomes this with a varying-$F$ encoding that is **zero-error randomized (Las Vegas)** via Huxley's short-interval prime number theorem. Establishing deterministic $\mathsf{NP}$- or $\mathsf{\#P}$-completeness for pairwise-coprime $P_4$ remains open; a deterministic polynomial-time algorithm finding a prime in $[x, x + x^{3/4}]$ (or a polylogarithmic consecutive prime-gap bound) would immediately derandomize Theorem 8.1.
2. **Fixed vs. variable bipartite graph $G$ (and unary $P$ in Theorem 9.1(3)):** Theorem 6.1 classifies every *fixed* connected simple bipartite graph $G$ (the star decision algorithm invokes Lenstra's fixed-dimension IP theorem, which is not polynomial in the number of leaves when $G$ varies with the input, though Lemma 6.2 itself is polynomial in the number of rows and columns). Likewise, the arbitrary-interval disjoint-union reduction in Theorem 9.1(3) runs in time polynomial in *unary* $P$ (whereas parts 1 and 2 accept binary $P$).
3. **Standalone Lean replay** This package bundles the 11 Lean source files ([lean/PathSum/](lean/PathSum/)) and toolchain pin ([lean/lean-toolchain](lean/lean-toolchain)) without Mathlib sources or compiled `.olean` build trees. Independent replay from scratch requires a matching Lean 4.36.0 + Mathlib environment; the archived multi-checker verification receipt is summarized in [evidence/research06_paths_evidence.json](evidence/research06_paths_evidence.json).
