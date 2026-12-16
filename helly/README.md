# Two quantitative Helly theorems

**Corrections · Version 2.1 · 16 December 2026**

Both Helly papers now link to the correct [Rolnick and Soberón article](https://doi.org/10.1016/j.disc.2017.06.017). The relative Helly paper also corrects the link to [De Loera, La Haye, Rolnick and Soberón](https://doi.org/10.1007/s00454-016-9857-4). [Previous release](https://github.com/LucBefpon/lattice-counting/releases/tag/helly-v2).

The relative Helly paper now credits [Minas Pafis, Lemma 5.3 and equation (5.2)](https://arxiv.org/pdf/2612.09896v1#page=17) for the shallow-point bound and modular argument. His [Theorem 1.4](https://arxiv.org/pdf/2612.09896v1#page=4) gives the independent sampling estimates and implies existence of the inner approximation. The revision explains that implication and distinguishes the outer deletion argument, deterministic selection and simultaneous covering. The Lean sources, tests and verification records are unchanged. [Original release](https://github.com/LucBefpon/lattice-counting/releases/tag/helly-v1).

| Paper | Main question | Files |
| --- | --- | --- |
| Relative Helly bounds and shallow caps for the integer lattice | How few constraints suffice to preserve a lattice count up to a prescribed relative error? | [PDF](paper/helly.pdf) · [LaTeX](paper/helly.tex) |
| Near-full mass in the fractional Helly theorem | If many small groups of convex sets share mass, how large a subfamily can retain nearly that much mass? | [PDF](paper/fractional.pdf) · [LaTeX](paper/fractional.tex) |

The first paper gives matching bounds on the number of constraints and a colorful volumetric consequence in Section 4. The second uses the first paper's approximation results to prove a fractional theorem for volume, lattice counts and mixed measures. Its Theorem 1.1 allows the subfamily fraction to depend on the permitted loss. These results address the two questions in [Rolnick and Soberón, Section 5](https://arxiv.org/pdf/1504.01642#page=20).

[Download the joint release](https://github.com/LucBefpon/lattice-counting/releases/tag/helly-v2.1) · [Verification scope](VERIFICATION_SCOPE.md) · [Five Lean statements](lean/Audit.lean)

## Reproduce the checks

From this directory, use Python 3.11 or later and a SHA-256 utility.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -I -B checks/verify_all.py
~~~

Compare the results with the [test log](evidence/verify_all.log). The tests use the Python standard library. Floating-point output can vary slightly by platform.

With Elan, Lean 4.36.0 and Lake installed, run the following command. A first run downloads the pinned Mathlib sources and build cache and may require several gigabytes of disk space.

~~~sh
(cd lean && lake update && lake exe cache get && lake env sh check.sh)
~~~

The script compiles ten local modules and a statement audit into a temporary directory, prints axiom dependencies and runs a fresh kernel replay. Compare with the [standalone replay log](evidence/standalone-lean.log).

Run `sh paper/build.sh` with pdfLaTeX and Latin Modern fonts installed to rebuild both PDFs. Both manuscripts use [common.tex](paper/common.tex). TeX versions and fonts can change the resulting file hashes.

## Contributions and review

The project maintainer initiated and directed this research. OpenAI Codex, Gemini Neon and specialized AI agents contributed to the mathematics, software, formalization, review and writing. The preprints have not undergone independent human peer review. Corrections and independent reproductions are welcome.

[Third-party notices](THIRD_PARTY_NOTICES.md)
