# What was checked

## Formal argument

Read the [statement of oracleLaw](lean/Ellipse/OracleRule.lean), the [proof](lean/Ellipse/Oracle.lean) and the [record definition](lean/PathSum/Source.lean) together. Given a suitable oriented arithmetic record for an indexed subset-sum instance, the theorem bounds the grid size and number of tests. At most one quarter of the grid choices fail the test. Every query has positive integer parameters. Whenever the test accepts, subtracting the two main ellipse counts gives exactly four times the number of subsets with the required sum. Equal weights at different indices remain distinct.

The [audit](lean/Audit.lean) imports all 27 Ellipse and 11 PathSum modules. The [standalone run](evidence/standalone-lean.log) compiled those sources with warnings treated as errors and ran `leanchecker --fresh Audit` with Lean 4.36.0. The theorem reports only `propext`, `Classical.choice` and `Quot.sound`. The run used cached dependencies for the revision specified in [lakefile.toml](lean/lakefile.toml). It did not test a clean download of Mathlib.

The general counting reduction to subset sum, construction of the record, full bit complexity, probabilistic algorithm, approximation guarantee and appendix rely on the written proofs. A fresh replay of the stated theorem does not certify those further arguments.

## Finite checks

- [Candidate A](evidence/candidate_a.log) tests the geometric argument. [Candidate B](evidence/candidate_b.log) tests the random-scale argument in the appendix. The scripts retain the names of the early drafts. References to reconstruction.md correspond to the second argument, and paths.tex refers to the [oriented-residue construction](https://github.com/LucBefpon/lattice-counting/releases/tag/paths-v1). The scripts require no manuscript inputs.
- [Divisor tests](evidence/divisor_bound.log) check the arithmetic behind the alternative proof.
- [Slice tests](evidence/slices.log) compare row and column counts and test the area error estimate on 4,500 ellipses. The written argument uses monotonicity of the horizontal slice length, including when the boundary passes through a grid corner.

Small instances permit exhaustive counts. Full-size examples test parameter bounds and construction of queries. Finite tests alone cannot prove the universal estimates.
