# Verification Scope, Matrix, and Limitations (`lattice-quadratic-iqp`)

This guide describes verification of *Integer quadratic programming with few constraints: A fixed matching objective and a reduction to a box* (`paper/quadratic.pdf`, `paper/quadratic.tex`), separating:

- **(A)** Formal Lean 4.36.0 theorems in `lean/Conic/` (`research06` provenance in `evidence/research06_quadratic_evidence.json`) versus unformalized mathematical proofs,
- **(B)** Optimization versus Diophantine equation solving and deterministic-only reduction guarantees,
- **(C)** Finite exact-arithmetic computational verification (`checks/verify_quadratic.py`, `evidence/verify_quadratic.log`), and
- **(D)** Explicit technical limitations and open questions.

---

## (A) Lean 4 Formalization Scope (`lean/Conic/`)

### 1. Verification Status and Upstream Provenance

- **Bundled sources:** `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`) and all **24** Lean source files in `lean/Conic/` (5 specification/reader modules and 19 proof modules; 352 declarations, 217 theorems).
- **Zero `sorry`, standard axioms only:** All 24 modules compile with zero elaboration warnings/errors, zero `sorry` placeholders, and depend strictly on Lean's three standard axioms: `["Classical.choice", "Quot.sound", "propext"]`.
- **Transparent provenance note:** This standalone package bundles the Lean source files without multi-gigabyte Mathlib / `.olean` build caches. Every bundled `lean/Conic/*.lean` file matches **byte-for-byte (24/24 SHA-256 match)** the exact source files verified in the upstream integrated 315-module Lean 4.36.0 `research06` run (`Study.Release`), recorded in sanitized form in `evidence/research06_quadratic_evidence.json`. In `research06`, all six `Conic` statement targets and all 18 `Conic` auxiliary (`further`) targets passed:
  - Fresh Lean 4.36.0 kernel replay (`Study.Release --fresh`),
  - `leanchecker` and `leanchecker-paranoid` (`Lean default kernel accepts the solution`),
  - `Nanoda` (52,526 declarations checked, all 6 `Conic` statement targets and all 18 `further` targets verified),
  - `Lean4Lean` (50,431 declarations checked, all 6 `Conic` statement targets verified), and
  - Isolated-versus-comparison literal statement verification (6/6 `Conic` statements matched identically; 14/14 rejected tampering controls verified).
  Because `research06` verified the integrated upstream build rather than a detached 24-module package build alone, it is documented here strictly as upstream provenance backed by exact per-file SHA-256 digests.

### 2. Formalized `Conic` Statement Targets and Exact Parameter Differences

In `Conic`, positions are indexed by `Pos k := Fin (k+1)` (so `k+1` in Lean corresponds to $k$ positions in the paper).

| Lean Theorem (Proof Module) | Literal Specification (Reader Module) | Paper Counterpart | Exact Parameter / Scope Differences vs. `paper/quadratic.tex` |
| --- | --- | --- | --- |
| `Conic.rigid` (`Away.lean`) | `Conic.smallProducts` (`Rule.lean`) | §2.1 eqs. (2.5)–(2.6) | **Exact match** (signed nonzero $x, y$; proves $q_i \cdot \mathrm{price} \le b_0 \le (q_i+2)\cdot \mathrm{price}$ and $4\lvert xy\rvert < b_0 \implies \exists!\, j < l$ on ray $j$). |
| `Conic.synchronize` (`Sync.lean`) | `Conic.syncLaw` (`Rule.lean`) | §2.4 base-$M$ sync & eq. (2.15) | **Exact match** (signed nonzero $r_i$; proves unique nonzero $t$ with $r_i \gcd m = t m_i$). |
| `Conic.label_test` (`Labels.lean`) | `Conic.labelLaw` (`Network.lean`) | §2.2 eq. (2.7) | **Exact match** ($1 \le L < P(x)$ pairwise coprime $\implies$ clique $\iff \mathrm{shared}=\mathrm{total}$, else $L\cdot\mathrm{shared}<\mathrm{total}$). |
| `Conic.transfer` (`Transfer.lean`) | `Conic.transferLaw` (`Certificate.lean`) | §2.4 core transfer (positive sublevel) | Conditional on explicit 15-field local certificate `Ready G D`: uses **integral** $W > 0$, `budget = 2(k+1)W`, `upper = R * budget`, and the looser §5 integer bounds $3W V_0^{2(k+1)} \le 4\cdot\mathrm{amount}$ and $2\cdot\mathrm{amount} \le 3W L_0^{2(k+1)}$. Restricts to positive `Point k` (`feasible`), proving bijection and no-clique gap. |
| `Conic.equations` (`Box.lean`) | `Conic.equationLaw` (`Quadratic.lean`) | Theorem 1.1(1)–(2) (both IQP families) | Conditional on `Ready G D` + `disjoint D` (pairwise coprime moduli). Constructs `E := packet D` with integral $W$, $T = 2(k+1)W$, ordinary representatives $A_i, B_i \in [N, 2N)$ (instead of odd/distinct/narrow-width), $U = 4(k+1)(T + N + 1)$ (instead of $4kN$), and square multiplier $H = RT + 1$ (instead of $1 + \lceil 2kRW \rceil$). Proves nonemptiness, bijections, and no-clique gaps for both `equation E` and `box E`. |
| `Conic.squarefree` (`Products.lean`) | `Conic.squarefreeLaw` (`Bilinear.lean`) | §4.4 bipartite $2k+3$ variable equation | Conditional on `Ready G D` + `disjoint D`. Uses shared matching coefficient `coeff = E.N * E.U` ($\Lambda = NU$) and `hub = coeff * (T+1) + 1`, proving exact bijection with positive solutions of the planar bipartite equation. |

Additional 18 auxiliary (`further`) theorems verified in `research06`: `Conic.on_line`, `Conic.no_two`, `Conic.priced`, `Conic.missing`, `Conic.exact_factor`, `Conic.small_scale`, `Conic.common_factor`, `Conic.successful`, `Conic.recovered`, `Conic.exact_count`, `Conic.merge`, `Conic.compressed`, `Conic.interval`, `Conic.slice_exact`, `Conic.box_exact`, `Conic.dominates`, `Conic.hub_unique`, and `Conic.hub_covers`.

### 3. Paper Results Outside Lean (Written Mathematical Proofs Only)

The following parts of `paper/quadratic.pdf` are **not** formalized in Lean and rest on written mathematical proofs (backed on finite instances by `checks/verify_quadratic.py`):
- Constructive existence and deterministic polynomial bit-time generation of a `Ready` + `disjoint` certificate via Sylvester resultants (Lemma 2.2 / `lem:balance`) and all polynomial bit-length bounds ($L \le P(n)\log_2 R$).
- Complexity-theoretic corollaries (`cor:gap`: $2^{L^{1-\alpha}}$ gap, $\#\mathsf{W}[1]$-hardness, circuit-to-clique parsimonious $\#\mathsf{P}$-completeness, and conditional $\beta_A^{o(d)}$ / $\beta_Q^{o(d)}$ lower bounds under the $k$-Clique hypothesis).
- Strengthened weight restrictions: odd, distinct, collectively coprime, narrow-width weights (2.4), integral right simplex at the lcm (§4.1), and odd pairwise-coprime duplication (`prop:pairs` and its signed $< N'$ variant, §4.2).
- Global signed solutions and the product objective (§3, eq. (3.1)).
- Diagonal $\{0,1,-1\}$ objective, $2k$-dimensional simplex with unimodular gcd basis $V$, and orthant + linear-slack equation (§4.3).
- The $(2k+5)$-variable unit-matching positive quadratic equation (`cor:positive`, §4.4).
- All path and path-forest reductions ($P_{4k+3}$, $P_{4k+7}$, $k P_4 + (k+4)P_3$, $(2k+4)P_4$) and the $P_2 \sqcup P_3$ Lenstra FPT decision result (`prop:paths`, §4.5).
- Multigraded Hilbert series layer minimization/counting and total-degree regrading (§4.6).

### 4. Bundled Lean Source SHA-256 Digests

| Package File | SHA-256 (`research06` Verified) |
| --- | --- |
| `lean/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lean/Conic/Away.lean` | `d7b7fecee423f3de22ae783848fc3377785ef0ac8f2dc3c1b534c348d1921145` |
| `lean/Conic/Base.lean` | `06319bd71828f5e13014b8b6cf68f3ae311bc7f1d47f7df8fd60b0ff56db8433` |
| `lean/Conic/Bilinear.lean` | `483cd3bb8606e92cb073234b6f77cd7e6dc9bb6f95e1787e78a8ec10346eea44` |
| `lean/Conic/Block.lean` | `7efb7c86b4712d5423cc6a30834726cf6b6866928e27a0f75d82414014eb8493` |
| `lean/Conic/Bound.lean` | `bb2be090f9e08647bf3106fd6e849389bcd6e0183805b70a03fee87618d25df8` |
| `lean/Conic/Box.lean` | `651562086a4d5cfc0f9742055bc34570db8f6c75a179b7f8741ce61b5243752a` |
| `lean/Conic/CRT.lean` | `f79e2eb29d3c205a7e50b015e1b0c7f55fac3f0599651fb2ac47344797341aa0` |
| `lean/Conic/Certificate.lean` | `4be0b1c2b0042fbbf663330382153d12e3311113adbb7bba22342ffa27c0fc4b` |
| `lean/Conic/Decode.lean` | `d17602b15eab493fbd57732b6e283f87a9fea68ee01005b64850e2652a116421` |
| `lean/Conic/Encode.lean` | `fcfa75346cb8d9920aff7efc7fd36a4e8ea7d8cc6c58d89b00f3db848b31e97f` |
| `lean/Conic/Equal.lean` | `8d07f71d353b21d104877c819f1bdd33c960a76094eb0b456fc6c2aa14faefde` |
| `lean/Conic/Gap.lean` | `c0654fc3d3965511380ec3e81f59512809e29ef5d4db327dfff151f53a28c74f` |
| `lean/Conic/Hubs.lean` | `d783be66a9928d5247dd7bf749814f1a581a698041c21dc0897ba4ed9f289c65` |
| `lean/Conic/Labels.lean` | `ecb2c1a746a97fa50f2bc0d483c29a5f55651b8afbcebab7dbed4912aa3e910b` |
| `lean/Conic/Linear.lean` | `fd0c9d9b14405a476517c02433996d064d6815f6ffca61ccc92cc935c00ae056` |
| `lean/Conic/Network.lean` | `39ec7d09dcb73d21f76e65c31e7db8ede3be3578e60cb35cbafa98fc8a3fd71f` |
| `lean/Conic/Prefix.lean` | `d702f0708f6488e8d8a266c4494e09503bf425592e9a611aa6a43b21c2b88ed0` |
| `lean/Conic/Products.lean` | `7d607bb9589aedaea1669ddfe142801dd7a66a5ce21e86206fa0d2feb4ce4823` |
| `lean/Conic/Quadratic.lean` | `0a6d627fb43b8e9f8ea293c7527ae3729f12e8539359e1c3b8655deb9ce06271` |
| `lean/Conic/Rule.lean` | `818b5c60e1ae34f8cdf042638e6c9a41e403b96469f1dabfa56038a85e739744` |
| `lean/Conic/Shape.lean` | `5ee119aca69e52624fd6d91e84fcaa4ec286ae37068d0cecca21d783407fdfb5` |
| `lean/Conic/Slack.lean` | `2db24858eb795ad9ea97c3d18bc3d4ed5624cf921bd46a4c3547557d6850c3b6` |
| `lean/Conic/Sync.lean` | `75bb1bd618753569d9d26da046f9bbf0e702e2c2677de06b249afd23d3f5b756` |
| `lean/Conic/Transfer.lean` | `f6b9e1b7d53af97b25040632d08aa8cd5bf6c1d5348088a58ac040a495131f87` |

---

## (B) Optimization vs. Equation Solving & Deterministic-Only Matrix

Every reduction in `paper/quadratic.pdf` runs in **deterministic** polynomial bit time (zero randomness is used anywhere in the paper), and the manuscript explicitly separates **quadratic / product / Hilbert-layer optimization over linear constraints** (§§1–4.3, §4.6) from **homogeneous positive quadratic Diophantine equation solving** (§§4.4–4.5).

| Paper Result | Problem Class | Variables ($d$) & Linear Ineqs ($m$) | Reduction / Algorithm Type | Hardness / Complexity & Gap | Lean Status |
| --- | --- | --- | --- | --- | --- |
| Theorem 1.1(1) & Cor. 1.2 | **IQP Optimization:** $\min \sum x_i y_i$ on $\sum(A_i x_i + B_i y_i) + Nz = NU$ over $\mathbb{Z}_{>0}$ | $d=2k+1$, $m=2k+3$ ($Q \in \{0,1\}$ after doubling) | **Deterministic** poly bit-time, parsimonious | $\mathsf{W}[1]$-hard ($d+m$), $\mathsf{NP}$-hard, $2^{L^{1-\alpha}}$ 2-sided gap, $\#\mathsf{W}[1]$-hard, $\#\mathsf{P}$-complete; $\beta_A^{o(d)}$ barrier | Conditional on `Ready` + `disjoint` (`Conic.equations`), looser $U$, $[N,2N)$ |
| Theorem 1.1(2) & Cor. 1.2 | **Box IQP Optimization:** $\min F + (\sum(A_i x_i + B_i y_i) - Nz)^2$ on $[1,U]^{2k+1}$ | $d=2k+1$, $m=4k+2$ ($A \in \{-1,0,1\}$) | **Deterministic** poly bit-time, parsimonious | Same as above; $\beta_Q^{o(d)}$ barrier under $k$-Clique hypothesis | Conditional on `Ready` + `disjoint` (`Conic.equations`), $H = RT+1$ |
| Section 3 (`eq:product`) | **Product Minimization** on single congruence ($\mathbb{Z}_{>0}^{2k}$ or $(\mathbb{Z}\setminus\{0\})^{2k}$) | $2k$ vars, 1 congruence | **Deterministic** poly bit-time (parsimonious on $\mathbb{Z}_{>0}^{2k}$; $\div 2$ signed) | $2^{L^{1-\alpha}}$ gap, $\#\mathsf{W}[1]$-hard, $\#\mathsf{P}$-complete | Written proof only |
| Section 4.1 | **IQP Optimization** on sloping facet interior of integral right simplex ($NU=\operatorname{lcm}$) | $d=2k+1$, $m=2k+3$; odd distinct $\gcd=1$, width $<1+\delta$ | **Deterministic** poly bit-time, parsimonious | Same count & gap as Theorem 1.1(1) | Written proof only |
| Prop. 4.1 (`prop:pairs`) | **IQP Optimization & Product Min** with odd pairwise-coprime weights, $NU=\operatorname{lcm}$ (and signed $< N'$) | $d=4k+1$ (opt) / $4k$ (prod), width $<1+\delta$ | **Deterministic** poly bit-time, parsimonious | Same count & gap | Written proof only |
| Section 4.3(1–3) | **IQP Optimization:** (1) diagonal $\{0,1,-1\}$ form; (2) $2k$-dim simplex; (3) orthant + linear-slack eq | (1) $3k+1$; (2) $d=2k, m=2k+1$; (3) $2k+1$ (or $2k+2$ eq) | **Deterministic** poly bit-time, parsimonious | Same count & gap | Written proof only |
| Cor. 4.2 (`cor:positive`) | **Quadratic Equation Solving:** $\sum c_{ij} X_i X_j = D_*$ over $\mathbb{Z}_{>0}$ (star or planar bipartite SP) | $2k+5$ vars (unit matching) or $2k+3$ vars (shared coeff $\Lambda$) | **Deterministic** poly bit-time, parsimonious | $\#\mathsf{W}[1]$-hard, $\#\mathsf{P}$-complete, $\mathsf{W}[1]$-hard decision | $2k+3$ bipartite variant formalized (`Conic.squarefree`, $\Lambda = NU$) |
| Prop. 4.3 (`prop:paths`)(1–3) | **Quadratic Equation Solving** on path / path-forest supports: $P_{4k+3}$, $P_{4k+7}$, $kP_4+(k+4)P_3$, $(2k+4)P_4$ | $4k+3$, $4k+7$, $7k+12$, $8k+16$ vars | **Deterministic** poly bit-time, parsimonious | $\#\mathsf{W}[1]$-hard, $\#\mathsf{P}$-complete | Written proof only |
| Prop. 4.3 (FPT) | **Quadratic Equation Feasibility** on disjoint union of $P_2$ and $P_3$ | Parameter $\lvert V\rvert$ (reduces to single linear eq in $\lvert E\rvert<\lvert V\rvert$ vars) | **Deterministic** FPT algorithm (Lenstra) | **FPT** (decision only; counting involves divisor function) | Written proof only |
| Section 4.6 | **Hilbert Series Layer Minimization / Counting** (polynomial & Stanley–Reisner rings; total-degree regrading) | Grading rank $2k+1$ (or $4k+1$ coprime) | **Deterministic** poly bit-time, parsimonious | $\#\mathsf{W}[1]$-hard, $\#\mathsf{P}$-complete, $2^{L^{1-\alpha}}$ gap on min (nonzero) coeff | Written proof only |

---

## (C) Finite Computational Verification Scope (`checks/verify_quadratic.py`)

Run from the package root with Python 3 (standard library only, exact `int`/`Fraction` arithmetic, zero floating-point operations, zero wall-clock timestamps in stdout):

```sh
python3 -I -B checks/verify_quadratic.py
```

Reference output saved in `evidence/verify_quadratic.log` (verified byte-identical across repeated runs via `diff -u`):
1. **Section 2.1 (2D CF lattice & `eq:away`):** 129 continued-fraction sequences (including $l=1$ and large jumps $q_j=100$) and 68,562 nonzero-coordinate lattice points; confirms adjacent determinants $\pm b$, `eq:lines`, strict monotonicity of ray slopes, primitivity, and `eq:away` (observed minimum off-line $|xy|/b = 1/2 \ge 1/4$).
2. **Sections 2.2–2.4, 3, 4.1, 4.3(1,3), and 5 (`Ready`):** 7 complete $k=2$ instances ($n \in \{2,3\}$, $R \in \{4,5,9,17\}$, $\delta \in \{1, 1/2, 1/4, 1/8\}$, moduli 35,603 to 170,028 bits; 48 label tuples total; signed multiples $r \in \{-3,-2,2,3\}$; both sum and product thresholds/gaps; nonemptiness witnesses $(N,N)$ and $(a_i^*, 1)$; LCM integral simplex slack; diagonal and orthant identities; and all 15 Lean `Ready` hypotheses on all 5 integral-$W$ instances).
3. **Section 4.2 (`prop:pairs`):** Exhaustive check of 823,654 vectors across six small boxes with full pairwise `gcd`, oddness, width $<1+\delta$, LCM slack, and exact duplication equivalence (both unsigned and signed $< N'$ variants), plus full lifts directly from a real `lem:main` output at 2,867,643-bit (unsigned) and 2,832,648-bit (signed $< N'$) moduli.
4. **Section 4.3(2) (unimodular gcd basis & $2k$-dim simplex):** Exact Bareiss determinants ($|\det U|=1$, $|\det V|=N$), integral simplex vertices ($V^{-1}(2kN e_j) \in \mathbb{Z}^{2k}$), interior witness $(a_i^*, 1)$, step bound $\le 2N$, and $\max\text{-bit}(V) < 3k\log_2 N$ on all 7 full $k=2$ instances and 3 synthetic $k \in \{3,4,5\}$ instances.
5. **Section 4.4 (`cor:positive`):** Independent positive-integer backtracking solver confirming exact solution bijections on 88 $(2k+5)$-variable equations (272 solutions) and 48 $(2k+3)$-variable equations (96 solutions), covering both star and planar bipartite series-parallel forms (with bipartiteness and $K_4$-minor-free series-parallel reduction checked directly).
6. **Section 4.5 (`prop:paths`):** Independent solver verifying exact bijections on 23 path and path-forest equations (33 solutions) across $P_{4k+3}$, $P_{4k+7}$, $k P_6 + 3 P_3$, $k P_4 + (k+4)P_3$ (unit middle edges), and $(2k+4)P_4$, plus 4 $P_2 \sqcup P_3$ linear-equation feasibility equivalence checks.
7. **Section 4.6 (Hilbert series):** Direct enumeration of 244 monomials across 47 fine degrees for both rings and exact multiset match under the $e_j \mapsto a_j e_j$ total-degree regrading.

**Optional `--large` mode** (`python3 -I -B checks/verify_quadratic.py --large`, several minutes): additionally constructs and verifies two $k=3, n=3$ instances end-to-end:
- $(n=3, k=3, K_3 \setminus e, R=4, \delta=1$, integral $W)$: `cliques=0`, `N_bits=3,024,399`, verifying all 15 Lean `Ready` fields and all 27 label tuples strictly above both sum and product gaps.
- $(n=3, k=3, K_3, R=4, \delta=1$, rational $W)$: `cliques=1`, `N_bits=4,309,455`, verifying all 27 label tuples.

**Scope of the tests** Finite computational tests catch algebraic, indexing, and constant-factor errors on concrete instances and verify selected rays at multi-megabit parameter scales, but they do **not** exhaustively enumerate full boxes of the final size and never replace mathematical or formal proofs.

---

## (D) Explicit Limitations and Open Questions

1. **Polynomial bit-length degree:** While the output encoding length is rigorously polynomial in $n$ and strictly linear in $\log_2 R$ ($L \le P(n)\log_2 R$, sufficient for Corollary 1.2's $2^{L^{1-\alpha}}$ gap and conditional $\beta_A^{o(d)}$ / $\beta_Q^{o(d)}$ lower bounds), the explicit construction via $\binom{k}{2}$ Sylvester resultants yields an integer bit length of order $O(n^{12}\log n + n^{10}\log R)$ (total matrix encoding $O(n^{14}\log n \cdot \log R)$ for fixed $\delta$). Tightening the polynomial degree in $n$ (or removing resultants in favor of smaller coprime moduli) remains an open engineering and number-theoretic problem.
2. **Zaremba index vs. all-nonzero coordinates (§3):** The product minimization hardness in Section 3 requires every coordinate of $(x,y)$ to be nonzero. The classical Zaremba index instead minimizes $\prod_j \max(1, |h_j|)$ over all nonzero vectors of the dual lattice, permitting zero coordinates. Because the decoding proof relies essentially on ruling out zero coordinates, the complexity of computing or approximating the classical Zaremba index remains open.
3. **Worst-case deterministic reductions vs. randomized / average-case / range-relative models:** Every reduction here is deterministic and worst-case. Consequences for randomized algorithms depend on randomized hardness assumptions for $k$-Clique rather than deterministic $g(k)n^{o(k)}$ barriers. Likewise, average-case / smoothed IQP complexity and range-relative approximation guarantees (such as Del Pia's error bound relative to the full objective range, distinct from multiplicative approximation relative to the strictly positive minimum) are outside the scope of these lower bounds.
4. The [standalone replay](evidence/standalone-lean.log) checks all 24 local modules and six target statements. The [integrated summary](evidence/research06_quadratic_evidence.json) records the separate 315-module build.
