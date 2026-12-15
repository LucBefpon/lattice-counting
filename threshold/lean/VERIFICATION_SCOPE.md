# Lean 4 Formal Verification Scope

This package contains **60 Lean 4 source files**:
- **53 baseline modules** (`Approx/`, `Lookup/`, `Threshold/`, `Upper/`, `Verifier/`) from the pinned research record, and
- **7 standalone bit-length modules** (`Followup/BitLength.lean`, `Followup/OddPrimes.lean`, `Followup/WavesBounds.lean`, `Followup/CircuitBounds.lean`, `Followup/Theorem11.lean`, `Followup/SparseBound.lean`, `Followup/Audit.lean`).

The research build compiled 60 local modules against 1,139 pinned dependency modules. Fresh kernel replay of Followup.Audit passed with Lean 4.36.0. The archived receipt records the original manuscript hashes, before the editorial changes in this release. The seven follow-up Lean files are unchanged. See the package SHA256SUMS for the current files.

## 1. Formally Verified in Lean 4.36.0 (Standard Axioms Only)

Every theorem listed below depends **only** on `[propext, Classical.choice, Quot.sound]`:

| Theorem | Module | Verified Content |
| --- | --- | --- |
| `Lookup.solution` | `Lookup/Reciprocity.lean` | Finite Dedekind–Rademacher reciprocity over $\mathbb{Q}$ (Lemma 5.1) |
| `Threshold.solution` | `Threshold/Transfer.lean` | Exact block bijection and tail monotonicity (Lemma 2.1) |
| `Threshold.waves` | `Threshold/Waves.lean` | Existential form of Proposition 4.1 |
| `Verifier.solution` | `Verifier/Universal.lean` | Existential multi-level bijection for abstract local predicates (LSB-first `Verifier.code`) |
| `Followup.waves_bounded` & `waves_recovers_baseline` | `Followup/WavesBounds.lean` | Witness-preserving strengthening of `Threshold.waves` with explicit intermediate (`qs.length ≤ 3s+4`, `b ≤ (VN+1)^(3s+4)`) and output (`a, b, c, L, T, H`) bit-length bounds |
| `Followup.circuit_bounded` & `circuit_recovers_baseline` | `Followup/CircuitBounds.lean` | Witness-preserving strengthening of `Approx.Translation.circuit` with explicit denominator `U`, term-count, energy, and bit-length bounds |
| `Followup.verifier_bounded` & `verifier_recovers_baseline` | `Followup/CircuitBounds.lean` | Witness-preserving strengthening of `Verifier.solution` parameterized by wire count `v`, prime bound `B_p`, and table row sum `R` |
| `Followup.unbounded_scope_exponential_rows` | `Followup/CircuitBounds.lean` | Proves that without a scope bound, `Verifier.statement` admits a check with `rows ≥ 3^v` |
| `Followup.exists_factors_poly` | `Followup/OddPrimes.lean` | Unconditional Erdős–Chebyshev central-binomial proof of `v` distinct odd primes `≤ 4(v+4)^2` (no PNT) |
| `Followup.theorem11_with_factors` & `theorem11_unconditional` | `Followup/Theorem11.lean` | Existence and size bounds in Theorem 1.1 for acyclic fan-in $\le 2$ Boolean circuits (`Circuit m n g`) with MSB-first `[y]` (`msbCode`) using the exact product-denominator construction: `bitLen N ≤ 10(v+4)bitLen(v+4)` and `intBitLen {b,c,T,κ} ≤ 10^8 (v+4)^14 bitLen(v+4)` |
| `Followup.sparse_designated_term_bound` | `Followup/SparseBound.lean` | Proves `H ≤ 2v + 4g + 1` and `s ≤ 9H + 1 + m ≤ 54v + 10 ≤ 55v + 10` for designated-output-wire sparse synthesis |
| `Followup.sparse_theorem11_with_factors` & `sparse_theorem11_unconditional` | `Followup/SparseBound.lean` | Existence and size bounds in Proposition 7.2 for acyclic fan-in $\le 2$ Boolean circuits using binary-restricted sparse gate tables and single common denominator `U = 4 N_0`: `bitLen N ≤ 10(v+4)bitLen(v+4)` and `intBitLen {b,c,T,κ,L,H_0} ≤ 20000 (v+4)^2 bitLen(v+4)` (`O(v^2 log(v+2))` bits) |

## 2. Written Mathematical Arguments (NOT Formalized in Lean)

- **Deterministic Turing-machine runtime bounds** and polynomial-time computability of the encoding and decoding bijections (Lean witnesses prove existence and explicit output/intermediate integer bit-length bounds, not TM step counts).
- **Lemma 2.2** (continuous vertical translation bounds on the triangle $\mathcal{T}$).
- **Lemma 8.1** (lexicographic CRT ranking via groups of $n+2$ primes $> 1000$).
- **Propositions 8.2–8.3** ($\mathsf{FP}^{\mathsf{NP}}$-completeness of vertical triangle minimization; $\#\mathsf{P}$-completeness of component count and scaled measure).
- **Theorems 1.2–1.3 and Corollary 7.1** ($\mathsf{NP}$, $\mathsf{FP}^{\mathsf{NP}}$, $\#\mathsf{P}$, $\#\!\cdot\!\mathsf{NP}$, $\#\!\cdot\!\mathsf{coNP}$, $\Pi_2^{\mathsf{P}}$ completeness classifications, two-coin polynomial-time algorithms, and Ehrhart/simplex lifts).

## 3. Reproducing Lean Kernel Verification

Given Lean 4.36.0 (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and precompiled Mathlib4 (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) `.olean` directories:

```sh
python3 -I -B lean/verify_lean.py --mathlib-path /path/to/mathlib4-oleans --workers 3
```
