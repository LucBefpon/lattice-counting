# Integer quadratic programming with few constraints

Preprint for review · Version 1 · 16 December 2026

[Read the paper](paper/quadratic.pdf) · [Verification scope](VERIFICATION_SCOPE.md) · [Release](https://github.com/LucBefpon/lattice-counting/releases/tag/quadratic-v1)

How hard is it to minimize $x_1 y_1 + \cdots + x_k y_k$ over positive integers satisfying one positive linear equation? The paper reduces the clique problem to this optimization problem and a related problem on an integer box. It proves W[1]-hardness when the parameter counts both variables and linear constraints. The number of solutions below or at the constructed threshold equals the number of cliques of size $k$.

## What Lean checks

Twenty-four Lean modules verify the correspondence with cliques and the gap in objective values under explicit arithmetic hypotheses. The construction of the required certificates, bit bounds and complexity consequences rely on written proofs. See the [six target statements](lean/Audit.lean), [fresh standalone kernel replay](evidence/standalone-lean.log) and [earlier integrated verification summary](evidence/research06_quadratic_evidence.json). The standalone replay used an existing dependency cache. Each of the six target proofs uses only standard Lean axioms.

## Reproduce the checks

Run these commands from this directory. Check file integrity before rebuilding. The numerical tests use only the Python standard library.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -I -B checks/verify_quadratic.py > test-output.log
diff -u evidence/verify_quadratic.log test-output.log
~~~

The extended test includes both three-vertex instances. Run `python3 -I -B checks/verify_quadratic.py --large` and compare with [the extended log](evidence/verify_quadratic_large.log). The largest modulus has over four million bits. Allow several minutes.

For the Lean replay, use Lean 4.36.0, Lake and Python 3.11 or later. On a clean installation, fetching Mathlib requires network access and several gigabytes of disk space. The check script compiles the local sources in a temporary directory, checks their statements, prints the axioms and runs the kernel replay.

~~~sh
(cd lean && lake update && lake exe cache get && lake env sh check.sh)
~~~

To rebuild the PDF with pdfLaTeX, run `sh paper/build.sh`. TeX versions and installed fonts can change the PDF bytes.

## Contributions and review

The project maintainer initiated and directed the research. OpenAI Codex, Gemini Neon and specialized AI agents contributed to the mathematics, software, formalization, review and writing. This preprint has not undergone independent human peer review. Corrections and independent reproductions are welcome.

[Third-party notices](THIRD_PARTY_NOTICES.md)
