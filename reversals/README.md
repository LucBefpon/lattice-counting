# The first reversal of exact Frobenius levels

**Three generators and a reflection in a rectangle**

Preprint for review · Version 1 · 15 December 2026

[Read the paper](paper/reversals.pdf) · [LaTeX source](paper/reversals.tex) · [Formal verification scope](lean/VERIFICATION_SCOPE.md)

## Summary

For a primitive triple $A = (A_1, A_2, A_3)$ of positive integers, let $g_j(A)$ denote the largest integer having *exactly* $j$ nonnegative integer representations by $A$, left undefined if level $j$ does not occur. A *reversal at $j$* means that both levels occur and $g_j(A) > g_{j+1}(A)$.

Shallit and Stankewicz found that $g_{14}(8,9,15)=172$ and $g_{15}(8,9,15)=169$. Their [Conjecture 5](https://math.colgate.edu/~integers/l2/l2.pdf) asks whether any irredundant primitive triple can give an earlier reversal. We prove that the first index is **14**, even allowing redundant triples. The proof combines gcd normalization following Brown et al. and Woods with a reflection of lattice points in a rectangle. At a reversal the largest normalized generator satisfies $c \le 2j+1$, which bounds the remaining search.

Every primitive triple reversing at 14 reduces to $(3,5,8)$, an example previously given by Brown et al. Section 5 classifies the triples that reduce to it. For irredundant triples, the possible positive gaps $g_{14}-g_{15}$ are exactly the positive integers other than powers of two.

If all three coins are necessary and every pair is coprime, the first reversal occurs at **29**. Exactly three unordered triples attain it.

| Denominations | Largest amount with 29 representations | Largest amount with 30 representations |
| --- | ---: | ---: |
| 3, 7, 11 | 107 | 105 |
| 4, 9, 11 | 142 | 141 |
| 5, 9, 16 | 193 | 192 |

## Verification

[Reversal.solution](lean/Reversal/Result.lean) proves the [four-part statement](lean/Reversal/Statement.lean) covering the first index 14, its witness, uniqueness after normalization and the reflection bound. The result at 29, the analysis of missing levels and the classification of lifts and gaps rely on written arguments with separate computational checks. See the [verification guide](lean/VERIFICATION_SCOPE.md) for the precise scope and Lean commands.

| Program | What it checks | Output |
| --- | --- | --- |
| [Dynamic programming](research/checks/reversals.py) | Both finite searches, with 1,016 and 7,189 triples respectively, and the order of attained levels | [Log](research/evidence/reversals.log) |
| [Merging progressions](research/checks/level_orders.py) | Recomputes the reversals using a different counting algorithm | [Log](research/evidence/level_orders.log) |
| [Independent tests](research/checks/test_reversals.py) | Includes 39,762 sorted primitive triples with entries up to 65 and gap counts through 500 | [Log](research/evidence/test_reversals.log) |

Run these commands inside the `reversals` directory. The scripts use Python 3.11 or later and the standard library. Verify the checksums before rebuilding.

```sh
shasum -a 256 -c SHA256SUMS
python3 -I -B research/checks/reversals.py
python3 -I -B research/checks/level_orders.py
python3 -I -B research/checks/test_reversals.py
```

To rebuild the PDF with a local TeX Live installation, run `sh paper/build.sh`. Different TeX installations may produce different PDF bytes.

## Provenance

The repository maintainer initiated and directed the research and commissioned a separate review. OpenAI Codex and other AI assistants contributed to the mathematics, formalization, tests, review and writing. This preprint has not undergone independent human peer review. [Corrections and independent reproductions](https://github.com/LucBefpon/lattice-counting/issues) are welcome.

[Checkpoint 10](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-10) records a digest of the private archive containing an earlier draft. The [public release](https://github.com/LucBefpon/lattice-counting/releases/tag/reversals-v1) has its own checksums. See [third-party notices](THIRD_PARTY_NOTICES.md).
