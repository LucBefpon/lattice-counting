#!/usr/bin/env python3
"""Independent adversarial test suite for the reversals paper.

Covers:
1. Reflection identity and edge cases (including a=1 and a=b=c=1).
2. Independent third-method exact computation (Popoviciu/two-coin slice sum)
   cross-checked against dynamic programming for K=14 (all pairwise coprime)
   and K=29 (pairwise coprime irredundant), plus extended sanity checks.
3. Full check of Corollary 4.1: missing levels and strict monotonicity across
   all attained levels (not only adjacent levels), including a=1 lifts such as
   (6, 10, 15).
4. Brute-force search over ALL primitive triples (A1 <= A2 <= A3 <= 65)
   without assuming normalization, testing Theorem 1.1, Theorem 5.1,
   Corollary 5.2, and the irredundancy criterion d3 > 1 directly.
5. Exhaustive verification of the gap counting formula and injectivity for
   all 1 <= D <= 500, plus direct DP checks on lifts and unbounded-gap
   constructions (da, db, c).
6. Direct verification of cited literature examples (Brown et al. Remark 6,
   Shallit & Stankewicz witness).
7. Independent mirror of the Lean finite check bounds (110, 13).
"""
from itertools import combinations
from math import gcd


def dp_counts(a, b, c, limit):
    p = [1] + [0] * limit
    for coin in (a, b, c):
        for t in range(coin, limit + 1):
            p[t] += p[t - coin]
    return p


def slice_reps(a, b, c, t):
    """Third method: exact sum over c-coordinate using two-coin formula for (a,b)."""
    # Assumes gcd(a, b) == 1.
    e = pow(b, -1, a)
    ab = a * b
    total = 0
    for s in range(t, -1, -c):
        r = (e * s) % a
        total += (ab + s - b * r) // ab
    return total


def exact_maxima_dp(a, b, c, K):
    """Returns dict level -> max t in Z with p(t)=level for 0 <= level <= K+1,
    or None if absent. Handles a=1 cleanly via g_0 = -1."""
    assert 1 <= a <= b <= c
    H = max(b * c, 2 * c)
    while True:
        p = dp_counts(a, b, c, H)
        if min(p[H - a + 1 : H + 1]) > K + 1:
            break
        H *= 2
    g = {j: None for j in range(K + 2)}
    # Negative t all have p(t) = 0, so -1 is a candidate for level 0.
    g[0] = -1
    for t, val in enumerate(p):
        if val <= K + 1:
            g[val] = t
    return g, p


def is_irredundant_full(A):
    """Direct definition: no entry is a nonnegative integer combination of the others."""
    a, b, c = A
    def in_span(target, x, y):
        for i in range(target // x + 1):
            if (target - i * x) % y == 0:
                return True
        return False
    return (
        not in_span(a, b, c)
        and not in_span(b, a, c)
        and not in_span(c, a, b)
    )


def normalize(A):
    A1, A2, A3 = A
    assert gcd(gcd(A1, A2), A3) == 1
    d1 = gcd(A2, A3)
    d2 = gcd(A1, A3)
    d3 = gcd(A1, A2)
    D = d1 * d2 * d3
    a = (A1 * d1 // D, A2 * d2 // D, A3 * d3 // D)
    return a, (d1, d2, d3), D


def test_reflection_identity_and_edge_cases():
    checked = 0
    for c in range(1, 61):
        for b in range(1, c + 1):
            if gcd(b, c) != 1:
                continue
            for a in range(1, b + 1):
                if gcd(a, b) != 1 or gcd(a, c) != 1:
                    continue
                # Direct brute-force count in rectangle [0,c] x [0,b]
                rect_cnt = 0
                for y in range(c + 1):
                    for z in range(b + 1):
                        if (b * y + c * z - b * c) % a == 0:
                            rect_cnt += 1
                p_val = slice_reps(a, b, c, b * c - a)
                assert 2 * p_val + 2 == rect_cnt, (a, b, c, p_val, rect_cnt)
                assert rect_cnt >= c + 1
                # Also verify the tighter bound c + 3 (so c <= 2p - 1)
                assert rect_cnt >= c + 3, (a, b, c, rect_cnt)
                checked += 1
    print(f"[PASS] Reflection identity (including a=1 edge cases): {checked} triples checked")


def test_third_method_vs_dp_and_cor_attained():
    # Check K=14 (all pairwise coprime 1 < a < b < c <= 29) and also up to 31
    # Check K=29 (pairwise coprime irredundant 1 < a < b < c <= 59)
    for K, req_irred, expected_revs, expected_missing in [
        (14, False, [((3, 5, 8), 14, 52, 51)], [((2, 3, 5), 10), ((3, 4, 7), 14)]),
        (
            29,
            True,
            [
                ((3, 7, 11), 29, 107, 105),
                ((4, 9, 11), 29, 142, 141),
                ((5, 9, 16), 29, 193, 192),
            ],
            [((3, 4, 5), 24)],
        ),
    ]:
        revs = []
        missing = []
        count = 0
        for a, b, c in combinations(range(2, 2 * K + 2), 3):
            if gcd(a, b) != 1 or gcd(a, c) != 1 or gcd(b, c) != 1:
                continue
            full_irred = is_irredundant_full((a, b, c))
            fast_irred = not any((c - j * b) % a == 0 for j in range(c // b + 1))
            assert full_irred == fast_irred, (a, b, c)
            if req_irred and not full_irred:
                continue
            count += 1
            g, p = exact_maxima_dp(a, b, c, K)
            # Cross-check key values with independent slice_reps formula:
            # check bc-a, all attained maxima g[0..K+1], and the certifying tail
            assert slice_reps(a, b, c, b * c - a) == p[b * c - a]
            for j in range(K + 2):
                if g[j] is not None:
                    assert slice_reps(a, b, c, g[j]) == j
            H = len(p) - 1
            for t in range(H - a + 1, H + 1):
                assert slice_reps(a, b, c, t) == p[t] > K + 1

            # Check strict monotonicity on ALL attained levels in 0..K (Corollary 4.1)
            attained = [(j, g[j]) for j in range(K + 1) if g[j] is not None]
            for (j1, v1), (j2, v2) in zip(attained, attained[1:]):
                assert v1 < v2, (a, b, c, j1, v1, j2, v2)
            # Record missing levels in 0..K
            for j in range(K + 1):
                if g[j] is None:
                    missing.append(((a, b, c), j))
            # Check reversals at j in 0..K (g[j] > g[j+1], both defined)
            for j in range(K + 1):
                if g[j] is not None and g[j + 1] is not None and g[j] > g[j + 1]:
                    revs.append(((a, b, c), j, g[j], g[j + 1]))
        assert revs == expected_revs, (K, revs)
        assert missing == expected_missing, (K, missing)
        print(
            f"[PASS] K={K}, irred={req_irred}: {count} triples, "
            f"reversals={revs}, missing={missing}"
        )

    # Specifically inspect (2,3,5), (3,4,7), (3,4,5) around missing levels
    g235, _ = exact_maxima_dp(2, 3, 5, 14)
    assert g235[10] is None and g235[9] < g235[11]
    g347, _ = exact_maxima_dp(3, 4, 7, 15)
    assert g347[14] is None and g347[13] < g347[15]
    g345, _ = exact_maxima_dp(3, 4, 5, 29)
    assert g345[24] is None and g345[23] < g345[25]

    # Check (6,10,15) mentioned before Corollary 4.1
    assert is_irredundant_full((6, 10, 15))
    assert normalize((6, 10, 15))[0] == (1, 1, 1)
    g61015, _ = exact_maxima_dp(6, 10, 15, 14)
    assert g61015[0] == 29 and g61015[1] == 59 and g61015[2] is None and g61015[3] == 89
    att = [g61015[j] for j in range(15) if g61015[j] is not None]
    assert all(x < y for x, y in zip(att, att[1:]))
    print("[PASS] Missing-level examples (2,3,5), (3,4,7), (3,4,5), (6,10,15) verified")


def exact_maxima_dp_fast(a, b, c, K):
    """Streaming exact DP that stops as soon as `a` consecutive counts exceed K+1."""
    assert 1 <= a <= b <= c
    p = [1]
    g = {j: None for j in range(K + 2)}
    g[0] = -1
    g[1] = 0
    # Compute 2-coin counts p_bc on the fly: p_bc[t] = p_b[t] + p_bc[t-c]
    # Actually simplest exact incremental: p_a, p_ab, p_abc
    pa = [1]
    pab = [1]
    pabc = [1]
    streak = 0
    t = 0
    while streak < a:
        t += 1
        va = pa[t - a] if t >= a else 0
        pa.append(va)
        vab = va + (pab[t - b] if t >= b else 0)
        pab.append(vab)
        vabc = vab + (pabc[t - c] if t >= c else 0)
        pabc.append(vabc)
        if vabc <= K + 1:
            g[vabc] = t
            streak = 0
        else:
            streak += 1
    return g


def test_brute_force_primitive_triples(max_entry=65):
    """Brute-force ALL primitive triples 1 <= A1 <= A2 <= A3 <= max_entry
    WITHOUT using normalization, verifying Theorems 1.1, 5.1, Corollary 5.2."""
    hits_le_14 = []
    tested = 0
    for A3 in range(1, max_entry + 1):
        for A2 in range(1, A3 + 1):
            g23 = gcd(A2, A3)
            for A1 in range(1, A2 + 1):
                if gcd(A1, g23) != 1:
                    continue
                tested += 1
                g = exact_maxima_dp_fast(A1, A2, A3, 14)
                # Strict monotonicity on attained 0..14
                att = [g[j] for j in range(15) if g[j] is not None]
                assert all(x < y for x, y in zip(att, att[1:])), (A1, A2, A3, g)
                # Reversal check for j in 0..14
                for j in range(15):
                    if g[j] is not None and g[j + 1] is not None and g[j] > g[j + 1]:
                        assert j == 14, (A1, A2, A3, j, g[j], g[j + 1])
                        hits_le_14.append(((A1, A2, A3), g[14], g[15]))

    # Compare hits_le_14 against Theorem 5.1's parameterization!
    expected = {}
    for d1 in range(1, max_entry + 1):
        if gcd(3, d1) != 1:
            continue
        for d2 in range(1, max_entry + 1):
            if gcd(5, d2) != 1 or gcd(d1, d2) != 1:
                continue
            if 8 * d1 * d2 > max_entry:
                break
            for d3 in range(1, max_entry + 1):
                if gcd(8, d3) != 1 or gcd(d1, d3) != 1 or gcd(d2, d3) != 1:
                    continue
                A = tuple(sorted((3 * d2 * d3, 5 * d1 * d3, 8 * d1 * d2)))
                if A[2] > max_entry:
                    break
                D = d1 * d2 * d3
                S = sum(A)
                expected[A] = (68 * D - S, 67 * D - S, d3 > 1)

    found = {A: (g14, g15, is_irredundant_full(A)) for A, g14, g15 in hits_le_14}
    assert found == expected, (
        "Mismatch!",
        set(found) ^ set(expected),
    )
    print(
        f"[PASS] Brute-force over {tested} primitive triples (max <= {max_entry}): "
        f"all {len(found)} reversals at j<=14 occur at j=14 and match Theorem 5.1 exactly"
    )


def prime_factors(n):
    facs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            facs.append((d, e))
        d += 1
    if n > 1:
        facs.append((n, 1))
    return facs


def test_gap_counting_and_lifts():
    a = (3, 5, 8)
    for D in range(1, 501):
        # Formula from Section 5
        pfs = prime_factors(D)
        prod_all = 1
        prod_no3 = 1
        for p, _ in pfs:
            prod_all *= sum(1 for ai in a if ai % p != 0)
            prod_no3 *= sum(1 for ai in a[:2] if ai % p != 0)
        formula_count = prod_all - prod_no3

        # Direct enumeration of valid (d1, d2, d3) with d1*d2*d3 = D
        # Assign each prime power p^e to d1, d2, or d3
        assignments = [(1, 1, 1)]
        for p, e in pfs:
            pe = p ** e
            nxt = []
            for d1, d2, d3 in assignments:
                if a[0] % p != 0:
                    nxt.append((d1 * pe, d2, d3))
                if a[1] % p != 0:
                    nxt.append((d1, d2 * pe, d3))
                if a[2] % p != 0:
                    nxt.append((d1, d2, d3 * pe))
            assignments = nxt

        # Verify distinct unordered triples (no overcounting)
        unordered_all = set()
        unordered_irred = set()
        for d1, d2, d3 in assignments:
            assert d1 * d2 * d3 == D
            assert gcd(d1, d2) == gcd(d1, d3) == gcd(d2, d3) == 1
            assert gcd(3, d1) == gcd(5, d2) == gcd(8, d3) == 1
            A = (3 * d2 * d3, 5 * d1 * d3, 8 * d1 * d2)
            assert len(set(A)) == 3  # always distinct entries
            key = tuple(sorted(A))
            assert key not in unordered_all, f"Collision for D={D}: {key}"
            unordered_all.add(key)
            if d3 > 1:
                unordered_irred.add(key)

        assert len(unordered_all) == prod_all
        assert len(unordered_irred) == formula_count
        is_pow2 = (D & (D - 1)) == 0
        assert (formula_count > 0) == (not is_pow2), (D, formula_count)

    # Direct DP check on sample lifts for diverse D including redundant powers of 2
    sample_lifts = [
        (1, 1, 1),
        (2, 1, 1),
        (1, 2, 1),
        (4, 1, 1),
        (1, 1, 3),
        (2, 1, 3),
        (1, 2, 3),
        (1, 1, 5),
        (2, 1, 5),
        (1, 1, 7),
        (2, 3, 5),
        (4, 3, 5),
        (1, 1, 9),
        (1, 1, 15),
    ]
    for d1, d2, d3 in sample_lifts:
        A = (3 * d2 * d3, 5 * d1 * d3, 8 * d1 * d2)
        D = d1 * d2 * d3
        S = sum(A)
        assert is_irredundant_full(A) == (d3 > 1)
        # Verify by exact_maxima_dp on sorted A (keep sizes reasonable)
        if max(A) <= 150:
            g, _ = exact_maxima_dp(*sorted(A), 14)
            assert g[14] == 68 * D - S and g[15] == 67 * D - S, (A, g[14], g[15])

    # Check general unbounded-gap construction (d*a, d*b, c) with d == 1 mod c
    for (a0, b0, c0), idx, g_i, g_i1 in [
        ((3, 5, 8), 14, 52, 51),
        ((3, 7, 11), 29, 107, 105),
        ((4, 9, 11), 29, 142, 141),
        ((5, 9, 16), 29, 193, 192),
    ]:
        d = c0 + 1  # > 1 and == 1 mod c0
        A = (d * a0, d * b0, c0)
        assert gcd(gcd(A[0], A[1]), A[2]) == 1
        assert is_irredundant_full(A)
        norm_a, (d1, d2, d3), D = normalize(A)
        assert norm_a == (a0, b0, c0) and (d1, d2, d3) == (1, 1, d)
        g, _ = exact_maxima_dp(*sorted(A), idx)
        expected_gi = d * g_i + (d - 1) * c0
        expected_gi1 = d * g_i1 + (d - 1) * c0
        assert g[idx] == expected_gi and g[idx + 1] == expected_gi1
        assert g[idx] - g[idx + 1] == d * (g_i - g_i1)
    print("[PASS] Gap counting formula (1 <= D <= 500), lifts, and unbounded-gap lifts verified")


def test_literature_examples():
    # Brown et al. Remark 6 + Shallit & Stankewicz witness
    cases = [
        ((3, 5, 8), 14, 52, 51, False),
        ((3, 10, 16), 14, 107, 105, False),
        ((8, 9, 15), 14, 172, 169, True),
        ((2, 5, 7), 17, 43, 42, False),
        ((4, 7, 19), 35, 181, 180, False),
        ((2, 5, 17), 38, 103, 102, False),
        ((9, 11, 20), 38, 376, 369, False),
    ]
    for A, j, exp_gj, exp_gj1, exp_irred in cases:
        assert is_irredundant_full(A) == exp_irred, (A, exp_irred)
        g, _ = exact_maxima_dp(*sorted(A), j)
        assert g[j] == exp_gj and g[j + 1] == exp_gj1, (A, j, g[j], g[j + 1])
    print("[PASS] All 7 cited Brown et al. / Shallit-Stankewicz examples verified")


def test_lean_check_mirror():
    """Mirror Reversal/Check.lean & Reversal/Finite.lean to inspect margins on 110 and 13."""
    max_offset_needed = 0
    max_lookahead_needed = 0
    for c in range(2, 30):
        for b in range(2, c):
            if gcd(b, c) != 1:
                continue
            for a in range(2, b):
                if gcd(a, b) != 1 or gcd(a, c) != 1:
                    continue
                lim = 13 if (a, b, c) == (3, 5, 8) else 14
                u = b * c - a
                if slice_reps(a, b, c, u) > lim:
                    continue
                # Find smallest M where all i in 0..a-1 have p(u + M + i) > lim
                M = 0
                while not all(slice_reps(a, b, c, u + M + i) > lim for i in range(a)):
                    M += 1
                max_offset_needed = max(max_offset_needed, M)
                assert M <= 110, (a, b, c, M)
                d = pow(c, -1, b)
                for i in range(110):
                    if i < ((d * i) % b) * c:
                        continue
                    t = u + i
                    k = slice_reps(a, b, c, t)
                    if k > lim:
                        continue
                    # Check lookahead or no earlier k+1
                    found_step = None
                    for step in range(1, 14):
                        z = slice_reps(a, b, c, t + step)
                        if z == k or z == k + 1:
                            found_step = step
                            break
                    if found_step is not None:
                        max_lookahead_needed = max(max_lookahead_needed, found_step)
                    else:
                        assert all(slice_reps(a, b, c, s) != k + 1 for s in range(t)), (a, b, c, t, k)
    print(
        f"[PASS] Lean finite check mirror passed: max_offset_needed={max_offset_needed} (<=110), "
        f"max_lookahead_needed={max_lookahead_needed} (<=13)"
    )


def main():
    test_reflection_identity_and_edge_cases()
    test_third_method_vs_dp_and_cor_attained()
    test_brute_force_primitive_triples(max_entry=65)
    test_gap_counting_and_lifts()
    test_literature_examples()
    test_lean_check_mirror()
    print("ALL INDEPENDENT REVERSAL TESTS PASSED.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    main()
