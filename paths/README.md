# A single positive quadratic equation on a path

Preprint for review · Version 1 · 16 December 2026

[Read the paper](paper/paths.pdf) · [Verification scope](VERIFICATION_SCOPE.md) · [Release](https://github.com/LucBefpon/lattice-counting/releases/tag/paths-v1)

Consider the equation $Axy+yz+3Azw=N$ in positive integers, with $A$ and $N$ given in binary. The paper proves that deciding whether a solution exists is NP-complete and counting solutions is #P-complete. The main reduction preserves the number of solutions. The four-variable variant with pairwise coprime coefficients uses a separate zero-error randomized reduction.

## What Lean checks

Eleven Lean modules verify the arithmetic encoding and selected solution correspondences. The construction of the input data, running-time bounds and complexity classifications rely on written proofs. See the [six target statements](lean/Audit.lean), [fresh standalone kernel replay](evidence/standalone-lean.log) and [earlier integrated verification summary](evidence/research06_paths_evidence.json). The standalone replay used an existing dependency cache. Each of the six target proofs uses only standard Lean axioms.

## Reproduce the checks

Run these commands from this directory. Check file integrity before rebuilding. The numerical tests use only the Python standard library.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -I -B checks/verify_paths.py > test-output.log
diff -u evidence/verify_paths.log test-output.log
~~~

For the Lean replay, use Lean 4.36.0, Lake and Python 3.11 or later. On a clean installation, fetching Mathlib requires network access and several gigabytes of disk space. The check script compiles the local sources in a temporary directory, checks their statements, prints the axioms and runs the kernel replay.

~~~sh
(cd lean && lake update && lake exe cache get && lake env sh check.sh)
~~~

To rebuild the PDF with pdfLaTeX, run `sh paper/build.sh`. TeX versions and installed fonts can change the PDF bytes.

## Contributions and review

The project maintainer initiated and directed the research. OpenAI Codex, Gemini Neon and specialized AI agents contributed to the mathematics, software, formalization, review and writing. This preprint has not undergone independent human peer review. Corrections and independent reproductions are welcome.

[Third-party notices](THIRD_PARTY_NOTICES.md)
