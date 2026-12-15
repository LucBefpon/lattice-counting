# Three coins and a triangle

**The complexity of generalized Frobenius thresholds**

Preprint for review · Version 1 · 15 December 2026

[Paper](paper/threshold.pdf) · [LaTeX source](paper/threshold.tex) · [Circuit compiler](research/encode/three.py) · [Verification guide](lean/VERIFICATION_SCOPE.md)

How many ways can you make one amount with three coin denominations? With the amount specified in binary, this count can be computed in polynomial time. Now ask for the largest amount that can be made in fewer than a given number of ways. The paper proves that deciding whether this amount reaches a given bound is NP-complete when the required number of ways is itself an input in binary. The result holds even for pairwise coprime denominations where each coin is necessary.

## What the paper proves

- **Theorem 1.1** encodes a Boolean circuit using three denominations. Each possible input selects a consecutive multiplicity. The number of amounts with that multiplicity equals the number of accepting witnesses for the input.
- **Theorem 1.2** classifies decision, optimization and counting problems for the three denominations. The threshold result addresses [Nguyen and Pak, Conjecture 6.5](https://www.math.ucla.edu/~pak/papers/parametric8.pdf#page=15). The usual Frobenius problem has a fixed threshold of one.
- **Theorem 1.3** proves NP-completeness for testing whether a vertical translation of a rational triangle can bring its lattice-point count below a prescribed bound. It also treats dilations and tetrahedra.

Here $g_k$ is the largest nonnegative amount with **fewer than** $k$ representations, with value $-1$ if none exists. In the related [reversal paper](https://github.com/LucBefpon/lattice-counting/releases/tag/reversals-v1), the same letter denotes the largest amount with **exactly** a given number of representations. The two papers answer different questions.

## What has been checked

Lean proves the existence of a three-coin encoding for each circuit of fan-in at most two, with matching sets of witnesses and amounts. In the sparse construction each output integer needs $O(v^2 \log(v+2))$ bits for a circuit with $v$ wires. Fresh kernel replay of the audit module passed. The running time and complexity classifications rely on written proofs. The size estimate does not establish practical efficiency.

The [original verification receipt](lean/verification_receipt.json) predates the editorial changes. Its manuscript digests refer to the research draft. All Lean sources are unchanged. The package checksums below identify the edited edition. See the [verification scope](lean/VERIFICATION_SCOPE.md).

## Reproducible Commands

From the package root:

```sh
# 1. Verify file integrity
shasum -a 256 -c SHA256SUMS

# 2. Run all Python numerical checks (standard library only, assertions enabled)
python3 -I -B research/checks/test_sparse_bounds.py
python3 -I -B research/checks/circuit_counts.py
python3 -I -B research/checks/exact_multiplicity.py
python3 -I -B research/checks/coin_threshold.py

# 3. Compile sample 5-wire circuit
python3 -I -B research/encode/three.py research/encode/example.json

# 4. Rebuild PDF strictly with local TeX Live / TinyTeX
sh paper/build.sh

# 5. Re-run fresh Lean 4.36.0 compilation and leanchecker --fresh kernel replay
#    (requires Lean 4.36.0 and precompiled Mathlib4 .olean directory)
python3 -I -B lean/verify_lean.py --mathlib-path /path/to/mathlib4-oleans --workers 1
```

## Provenance

The repository maintainer initiated and directed this research and commissioned a separate review. OpenAI Codex, Gemini Neon and their subagents contributed to the mathematics, formalization, software, testing, review and writing. This AI-assisted preprint has not undergone independent human peer review. We make no claim of priority based on archive timestamps.
