# Lattice counting

## Counting lattice points in a single centered planar ellipse

Preprint for review · Version 2.1 · 16 December 2026

[The paper](ellipses/paper/ellipses.pdf) gives an elementary proof of #P-hardness under zero-error randomized reductions of expected polynomial bit cost. The revision explains how [Ganz’s earlier boundary formula](https://hexagonmath.org/pdf/2612.01309v1#page=69) already implies hardness with two filled counts. Each query concerns one ellipse. The reduction uses additional queries to certify its answer. Lean verifies the central counting argument given an arithmetic record.

[Sources and reproduction instructions](ellipses/) · [Verification scope](ellipses/VERIFICATION_SCOPE.md) · [Kernel replay](ellipses/evidence/standalone-lean.log) · [Release](https://github.com/LucBefpon/lattice-counting/releases/tag/ellipses-v2.1)

## Two quantitative Helly theorems

Companion preprints for review · Version 2.1 · 16 December 2026

- [Relative Helly bounds and shallow caps for the integer lattice](helly/paper/helly.pdf) bounds how few convex constraints suffice to preserve a lattice count up to a prescribed relative error.
- [Near-full mass in the fractional Helly theorem](helly/paper/fractional.pdf) gives conditions under which a large subfamily of convex sets shares almost the mass guaranteed for many small groups.

The revised relative Helly paper credits [Pafis](https://arxiv.org/abs/2612.09896v1) for the shallow-point bound, modular proof and independent sampling estimates. Both papers have updated reference links.

The main geometric results have written proofs. Ten Lean modules verify five supporting results. The [verification guide](helly/VERIFICATION_SCOPE.md) explains the scope of the formal proofs, the four export checks and the finite tests.

[Sources and reproduction instructions](helly/) · [Standalone kernel replay](helly/evidence/standalone-lean.log) · [Joint release](https://github.com/LucBefpon/lattice-counting/releases/tag/helly-v2.1)

## Integer quadratic programming with few constraints

Preprint for review · Version 1 · 16 December 2026

[Read the paper](quadratic/paper/quadratic.pdf) · [Proofs and tests](quadratic/) · [Verification scope](quadratic/VERIFICATION_SCOPE.md) · [Release](https://github.com/LucBefpon/lattice-counting/releases/tag/quadratic-v1)

How hard is it to minimize $x_1 y_1 + \cdots + x_k y_k$ over positive integers satisfying one positive linear equation? The paper reduces the clique problem to this optimization problem and a related problem on an integer box. It proves W[1]-hardness when the parameter counts both variables and linear constraints. The number of solutions below or at the constructed threshold equals the number of cliques of size $k$.

Twenty-four Lean modules verify the correspondence with cliques and the gap in objective values under explicit arithmetic hypotheses. The construction of the required certificates, bit bounds and complexity consequences rely on written proofs. The [standalone Lean replay](quadratic/evidence/standalone-lean.log) passed.

## A single positive quadratic equation on a path

Preprint for review · Version 1 · 16 December 2026

[Read the paper](paths/paper/paths.pdf) · [Proofs and tests](paths/) · [Verification scope](paths/VERIFICATION_SCOPE.md) · [Release](https://github.com/LucBefpon/lattice-counting/releases/tag/paths-v1)

Consider the equation $Axy+yz+3Azw=N$ in positive integers, with $A$ and $N$ given in binary. The paper proves that deciding whether a solution exists is NP-complete and counting solutions is #P-complete. The main reduction preserves the number of solutions. The four-variable variant with pairwise coprime coefficients uses a separate zero-error randomized reduction.

Eleven Lean modules verify the arithmetic encoding and selected solution correspondences. The construction of the input data, running-time bounds and complexity classifications rely on written proofs. The [standalone Lean replay](paths/evidence/standalone-lean.log) passed.

## From k-cliques to lattice counts and volumes of integral polytopes in dimension 2k

Preprint for review · Version 1 · Manuscript dated 15 December 2026

[Read the paper](guards/paper/guards.pdf) · [Proofs and tests](guards/) · [Verification scope](guards/VERIFICATION_SCOPE.md) · [Release](https://github.com/LucBefpon/lattice-counting/releases/tag/guards-v1)

A $k$-clique is a set of $k$ vertices with an edge between every pair. The paper shows how to recover the number of these sets from one exact count of integer points in a polytope of dimension $2k$. The construction works even with unary input and at most four variables per inequality. The paper also gives reductions for exact volume.

The ten Lean modules verify the finite-difference identity for lattice counts in Theorem 3.1, equation (3.3). The single-query construction, integrality, volume identities and complexity bounds rely on written proofs. The [standalone Lean replay](guards/evidence/standalone-lean.log) passed.

The [release ZIP](https://github.com/LucBefpon/lattice-counting/releases/download/guards-v1/guards-v1.zip) matches the integral-polytope package inside the private archive `Publication-17.zip` covered by [checkpoint 17](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-17). Use the [release checksums](https://github.com/LucBefpon/lattice-counting/releases/download/guards-v1/SHA256SUMS) to verify the PDF and ZIP directly.

## Counting with one positive equation

**From k-cliques to 3k + 1 almost equal, pairwise coprime weights** · Preprint for review · Version 1 · Manuscript dated 15 December 2026

[Read the paper](sparse/paper/sparse.pdf) · [Proofs and tests](sparse/) · [Verification scope](sparse/VERIFICATION_SCOPE.md) · [Release](https://github.com/LucBefpon/lattice-counting/releases/tag/sparse-v1)

How much information can a single linear equation encode? This paper shows how to recover the number of $k$-cliques in a graph from the number of nonnegative integer solutions of one equation with $3k+1$ positive weights. The weights can be pairwise coprime and arbitrarily close in relative size.

The seven Lean modules cover a reciprocity identity, modular arithmetic for continued fractions and the compression of two equations into one under the stated hypotheses. The full reduction and its running time rely on written proofs. The [standalone Lean replay](sparse/evidence/standalone-lean.log) passed.

The [release ZIP](https://github.com/LucBefpon/lattice-counting/releases/download/sparse-v1/sparse-v1.zip) matches the one-equation package inside the private archive `Publication-17.zip` covered by [checkpoint 17](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-17). Use the [release checksums](https://github.com/LucBefpon/lattice-counting/releases/download/sparse-v1/SHA256SUMS) to verify the PDF and ZIP directly.

## When the largest gap exceeds the last unique representation

**A classification for four generators and sharp extremal bounds** · Preprint for review · Version 1 · 15 December 2026

[Read the paper](four/paper/four.pdf) · [Proofs and tests](four/) · [Lean verification scope](four/VERIFICATION_SCOPE.md) · [Versioned release](https://github.com/LucBefpon/lattice-counting/releases/tag/four-v1)

With coins worth 24, 26, 36 and 39, the largest amount you cannot make is **181**. The largest amount you can make in exactly one way is only **175**. Shallit and Stankewicz gave this example. The paper classifies exactly when this reversal occurs for four positive denominations with greatest common divisor one, and gives a formula for the gap.

The [20 Lean modules](four/lean/Four/) cover the classification and gap formula given the two maxima, a local obstruction and the pairwise coprime case. The [standalone kernel replay](four/evidence/standalone-lean.log) passed. The existence of the maxima, sharp extremal bounds, asymptotic count and extensions to more generators rely on written proofs. The [Python checks](four/checks/verify_four.py) include exhaustive tests on 112,469 quadruples with entries at most 40.

The [checkpoint 16 commitment](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-16) covers the enclosing private archive `Publication-16.zip`. The [release ZIP](https://github.com/LucBefpon/lattice-counting/releases/download/four-v1/four-v1.zip) is byte-for-byte identical to the four-coin package inside that archive. The [release checksums](https://github.com/LucBefpon/lattice-counting/releases/download/four-v1/SHA256SUMS) cover the PDF and ZIP directly.

## Three coins and a triangle

**The complexity of generalized Frobenius thresholds** · Preprint for review · Version 1 · 15 December 2026

[Read the paper](threshold/paper/threshold.pdf) · [Proofs and tests](threshold/) · [Lean verification scope](threshold/lean/VERIFICATION_SCOPE.md) · [Versioned release](https://github.com/LucBefpon/lattice-counting/releases/tag/threshold-v1)

With three coin denominations, what is the largest amount you can make in **fewer than** $k$ ways? When $k$ is part of the input in binary, the paper proves that deciding whether this amount reaches a given bound is NP-complete. This holds even for pairwise coprime denominations where all three coins are necessary. The paper also studies how translating a rational triangle changes its lattice-point count.

The Lean proof shows that every Boolean circuit of fan-in at most two has a three-coin encoding matching its accepting witness counts. Each output integer needs $O(v^2 \log(v+2))$ bits for $v$ wires. The running time and complexity classifications rely on written proofs. The package includes the [kernel verification receipt](threshold/lean/verification_receipt.json) and four computational checks.

The [checkpoint 14 commitment](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-14) covers a private archive containing this release ZIP. Its digest applies to that enclosing archive. For the public PDF and ZIP, use the [release checksums](https://github.com/LucBefpon/lattice-counting/releases/download/threshold-v1/SHA256SUMS).

## The first reversal of exact Frobenius levels

Preprint for review · Version 1 · 15 December 2026

[Read the paper](reversals/paper/reversals.pdf) · [Proofs and tests](reversals/) · [Lean verification scope](reversals/lean/VERIFICATION_SCOPE.md) · [Versioned release](https://github.com/LucBefpon/lattice-counting/releases/tag/reversals-v1)

With coins worth 8, 9 and 15, the largest amount you can make in exactly 14 ways is 172. For exactly 15 ways, the maximum drops to 169. Shallit and Stankewicz gave this example and asked how early such a drop can occur.

We prove that **14 is the earliest possible index** for three positive denominations with greatest common divisor one. The Lean proof covers the lower bound, the example, a reflection bound and uniqueness after normalization. Under the additional requirements of pairwise coprimality and irredundancy, the first index is 29. The paper gives a written proof with separate computational checks for this second result.

## Arbitrary finite fluctuations in rational triangles and three-variable denumerants

Preprint for review · Version 1 · 15 December 2026

[Read the paper](paper/triangles.pdf) · [LaTeX source](paper/triangles.tex) · [Try an example](example.py) · [Verification scope](#verification-scope) · [Versioned release](https://github.com/LucBefpon/lattice-counting/releases/tag/triangles-v1)

Choose any finite list of integers. Can the number of lattice points in a triangle follow that list as the triangle grows, allowing the same constant to be added to every entry?

We give a construction in the plane. For a list $v_0,\ldots,v_{s-1}$ it produces a rational triangle $T$ and positive integers $M,K$ such that

$$
\left|(M+j)T\cap\mathbb{Z}^2\right| = K+v_j
\qquad (0\le j<s).
$$

Nguyen and Pak gave a construction in dimension $O(\log s)$ in [Corollary 1.6](https://www.math.ucla.edu/~pak/papers/parametric8.pdf#page=4). They conjectured in [Section 6.3](https://www.math.ucla.edu/~pak/papers/parametric8.pdf#page=15) that this dimension bound is sharp. Our proposed disproof uses three vertices in dimension two for every list. Dimension one cannot realize a drop of two at consecutive scales. The coordinates, starting scale and offset can be large. The construction takes polynomial time in the binary length of the explicit list.

The paper also gives a translation construction and a way to realize the same fluctuations by counting representations of consecutive amounts using three pairwise coprime coin denominations.

### Example

With Python 3.11 or later, run from the repository root.

```sh
python3 -I -B example.py 1 -1
```

For this list, the construction in Example 3.2 gives the following counts.

| Scale | Lattice points | After subtracting 19,730,308,694 |
| ---: | ---: | ---: |
| 2,944,068 | 19,730,308,695 | 1 |
| 2,944,069 | 19,730,308,693 | −1 |

The program prints the three inequalities and the coin weights, computes both counts and checks that subtracting the common offset recovers every entry. Replace `1 -1` with any nonempty list of integers. Even short inputs can produce very large parameters.

### Verification scope

The main theorems are **written mathematical proofs offered for independent review**. The full statements have not been checked in Lean. Corrections and independent reproductions are welcome in [Issues](https://github.com/LucBefpon/lattice-counting/issues).

| Check | Scope |
| --- | --- |
| [Triangle calculations](research/checks/triangle_lookup.py) | 9,874 entries including padding, with 10,481,192 columns enumerated directly in the smaller cases. [Output](research/evidence/triangle_lookup.log) |
| [Three-weight calculations](research/checks/three_coins.py) | 8,902 entries including padding in 1,117 lists, using a separate coin-counting formula. [Output](research/evidence/three_coins.log) |
| [Lean 4.36.0](lean/Triangle.lean) | Four integer identities for the determinant, telescoping sum, slack equation and forward change of weights. These passed fresh kernel replay using only the standard Lean axioms. |

The numerical tests are finite. To reproduce them, use Python with assertions enabled. Both programs use only the standard library.

```sh
python3 -I -B research/checks/triangle_lookup.py
python3 -I -B research/checks/three_coins.py
```

With Lean 4.36.0 and a local TeX Live installation, the following commands check the four lemmas and build the paper. The Lean file uses the standard library. The paper uses pdfLaTeX and the packages listed in [common.tex](paper/common.tex).

```sh
sh lean/check.sh
sh paper/build.sh
```

To verify the files in an unmodified release checkout, run `shasum -a 256 -c SHA256SUMS` before rebuilding. A local TeX installation may render different PDF bytes.

### Provenance

The repository maintainer initiated this investigation as part of a broader research project. OpenAI Codex and specialized subagents contributed to the mathematics, implementation, testing and writing. This is an AI-assisted preprint. It has not undergone independent human peer review.

Earlier SHA-256 commitments covered a working note in [checkpoint 5](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-5) and a manuscript draft in [checkpoint 6](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-6). Those digests identify the original private archives. This release makes the paper and accompanying checks publicly readable and has its own [checksums](https://github.com/LucBefpon/lattice-counting/blob/triangles-v1/SHA256SUMS). We make no claim of priority based on the earlier digests.
