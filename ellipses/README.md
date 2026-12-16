# Counting Lattice Points in a Single Centered Planar Ellipse

**Corrections · Version 2.1 · 16 December 2026**

In the approximation proof on page 3, the area can equal πY² when the two semiaxes are equal integers. The proof now uses ≥ at that step. The next strict bound follows from Y > 16/ε. [Previous release](https://github.com/LucBefpon/lattice-counting/releases/tag/ellipses-v2).

The paper now credits [David Ganz, Theorem 6.14 and the count on page 69](https://hexagonmath.org/pdf/2612.01309v1#page=69). His boundary formula already implies randomized counting hardness using two filled ellipses. Section 1 explains the counting reduction and the factor of four. The paper develops an elementary alternative using thin shells to certify an answer. The Lean sources, tests and verification records are unchanged. [Original release](https://github.com/LucBefpon/lattice-counting/releases/tag/ellipses-v1).

[Preprint](paper/ellipses.pdf) · [LaTeX source](paper/ellipses.tex) · [Verification scope](VERIFICATION_SCOPE.md) · [File hashes](SHA256SUMS)

How many integer pairs satisfy ax² + by² ≤ c for three positive integers written in binary? The paper gives a zero-error randomized reduction from #P counting problems with expected polynomial bit cost. Each query concerns a single centered ellipse. A trial uses several queries to test whether it can certify its answer. The simpler two-query procedure gives an upper bound and can overcount.

The paper includes an alternative proof using a divisor bound and a deterministic approximation scheme. The [Lean theorem](lean/Ellipse/Oracle.lean) covers the central counting argument of the first proof under an explicit arithmetic hypothesis. The manuscript states the limits of formal verification and describes the contributions of the project maintainer and AI systems. This is a preprint for review. Human scrutiny is welcome.

## Reproduce the checks

Run these commands from a clean copy of this directory. Verify the hashes before rebuilding the PDF. Use Python 3.11 or later, elan and a TeX Live installation with pdfLaTeX. The first Lake commands fetch the pinned dependencies and their cache, which can require several GB.

```sh
shasum -a 256 -c SHA256SUMS
sh paper/build.sh
python3 -B checks/test_slices.py
python3 -B checks/test_divisor_bound.py
python3 -B checks/test_candidate_a.py
python3 -B checks/test_candidate_b.py
(cd lean && lake update && lake exe cache get && lake env sh check.sh)
```

The two longer Python suites may take several minutes. Their progress messages include elapsed times, so compare the pass verdicts. The [Lean script](lean/check.sh) uses temporary build outputs and replays the audit with a fresh kernel. See the [dependency notices](THIRD_PARTY_NOTICES.md).
