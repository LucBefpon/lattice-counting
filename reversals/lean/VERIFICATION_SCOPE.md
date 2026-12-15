# Formal Verification Scope (`Reversal.solution`)

## Target statement

The Lean 4 theorem `Reversal.solution : Reversal.statement` (in `lean/Reversal/Result.lean`, proving the specification in `lean/Reversal/Statement.lean`) establishes the following four results for three positive integer generators.

1. **Lower bound (including redundant triples).** Every primitive triple with a reversal (`Drop a b c k`, meaning both exact levels `k` and `k+1` occur and `g_k > g_{k+1}`) satisfies `14 ≤ k`.
2. **Explicit irredundant witness.** `(8, 9, 15)` is primitive and irredundant, with `Last 8 9 15 14 172` and `Last 8 9 15 15 169` (hence `Drop 8 9 15 14`).
3. **Uniqueness of the normalized triple.** Every sorted pairwise coprime triple `1 < a < b < c` with `Drop a b c k` and `k ≤ 14` satisfies `a = 3 ∧ b = 5 ∧ c = 8 ∧ k = 14`.
4. **Reflection bound.** Every sorted pairwise coprime triple `0 < a ≤ b ≤ c` with `Drop a b c k` satisfies `c ≤ 2*k + 1`.

All finite case checks in `Reversal/Finite.lean` and `Reversal/Result.lean` are closed Boolean terms reduced directly by the Lean kernel via `decide +kernel` (no `native_decide`, no external oracle, no floating-point arithmetic).

## Claims outside the Lean proof

The following results in `paper/reversals.pdf` rely on written arguments, with separate Python checks of the finite computations.

- Theorem 1.2 (pairwise coprime irredundant triples, least reversal index `29` and complete list `(3, 7, 11)`, `(4, 9, 11)`, `(5, 9, 16)`). The finite search was independently checked by `research/checks/reversals.py` and `research/checks/level_orders.py`.
- Corollary 4.1 (strict monotonicity of attained levels across missing levels through `14` and `29`, and exact table of absent levels when normalized entries exceed `1`). The finite cases were checked by `research/checks/reversals.py`.
- Theorem 5.1, Corollary 5.2, the general unbounded-gap construction `(da, db, c)`, and the gap counting formula (written mathematical proofs).

## Reproduce the Lean check

From the `reversals/lean` directory, use Elan and Lake to fetch the toolchain and dependencies. The [toolchain](lean-toolchain) pins Lean 4.36.0 and the [Lake configuration](lakefile.toml) pins Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
lake update
lake exe cache get
lake env sh check.sh
```

The [script](check.sh) compiles the nine local modules into a fresh temporary directory, treating warnings as errors. It checks that `Reversal.solution` has type `Reversal.statement` and prints its axiom dependencies. Expect only `propext`, `Classical.choice` and `Quot.sound`. The script uses the installed Mathlib dependencies and removes its temporary files on exit.

## Verification record

The nine proof sources match the earlier project snapshot checked with fresh Lean kernel replay, leanchecker-paranoid, lean4lean and nanoda. The release preparation separately rebuilt all nine local modules against the pinned dependencies and checked the type and axiom list above. The reproduction script performs this local build and audit. The earlier cross-checks used separate tools and are outside the script.

[Independent computational tests](../research/checks/test_reversals.py) also exercise the reflection identity, finite search, lifts and gap formulas. These finite tests complement the written arguments.
