# Verification scope

The two papers give written proofs of their main geometric theorems. Lean verifies five supporting results about finite sets and modular arithmetic. The [audit](lean/Audit.lean) checks that each proof has the indicated type and prints its axiom dependencies.

| Lean theorem | What the proof covers | Statement |
| --- | --- | --- |
| `Shallow.single` | Isolation by an affine congruence for a witness list satisfying the segment and size conditions | [singleLaw](lean/Shallow/Rule.lean) |
| `Shallow.sparse` | The bound on the number of indexed events under a linear bound for every sample | [sparseLaw](lean/Shallow/Rule.lean) |
| `Shallow.wet` | A shallow point bound for integer scores under the stated exposure hypothesis | [wetLaw](lean/Shallow/Window.lean) |
| `Shallow.rows` | A bound on costly rows under the stated hypothesis on representing each sampled trace | [rowLaw](lean/Shallow/Window.lean) |
| `Shallow.Branch.growth` | Strict growth of a potential under the finite decomposition and gain hypotheses | [growthLaw](lean/Shallow/Branch.lean) |

For the last result the paper uses a real threshold $u>0$. Setting $t=\lceil u\rceil$ gives $F(t-1)<Fu$ for $F>0$. This explains why the formal hypothesis uses $F(t-1)$ when comparing with the gain. The passage from the geometry to these hypotheses is part of the written proof.

The geometric majorants, approximation and entropy bounds, continuous and mixed-measure limits, algorithmic bit costs, and fractional, colorful and piercing theorems require the mathematical arguments in the papers. Neither the formal checks nor the numerical examples establish priority.

## Two verification runs

1. In the [standalone run](evidence/standalone-lean.log), Lean 4.36.0 compiled all ten modules with warnings treated as errors. Fresh kernel replay passed. The five results use only `propext`, `Classical.choice` and `Quot.sound`.
2. The [integrated verification record](evidence/research09_helly_evidence.json) includes SHA-256 digests for the ten source files. Every file matches the corresponding source in a 383-module research build. Nanoda, Lean4Lean, leanchecker-paranoid and leanchecker accepted that larger export. The record gives the export digest and the check times. This package contains the Helly sources and their standalone replay script. The larger project and its export are separate.

## Finite tests

The [Python suite](checks/verify_all.py) runs eleven checks. They include exhaustive enumeration of forms for selected small traces, an integer comparison on 840 parameter tuples, packing examples, rounding estimates, threshold edge cases, and numerical tests for mixed measures. The [recorded results](evidence/verify_all.log) distinguish the selected examples from the general theorems. To reproduce the runs, see the [instructions](README.md).
