#!/usr/bin/env python3
"""Standalone standard-library verification suite for paper/four.tex.

100% deterministic, stdlib-only, fast runtime (< 30s).
Verifies every computational and analytical check cited in Section 10:
  1. 16 explicit boundary/literature cases (Theorem 1.1).
  2. Exhaustive DP check of all 112,469 primitive weakly increasing 4-tuples in [1, 40].
  3. Exhaustive DP check of all 98,656 primitive irredundant 4-tuples in [2, 52]
     (including all 13,782 pairwise coprime tuples and unique extremizer for M = 39..52).
  4. Exhaustive gluing check of all 4,142 irredundant reversals up to M = 150
     (Theorem 1.2 bound, unique extremizer, minimum least entry 10).
  5. Theorem 2.1 tested on 501 non-maximal pseudo-Frobenius gaps (f < F).
  6. Proposition 6.2 verified for J = 1..4 at P = 6J + 2 and sharp failure at P = 6J + 1.
  7. Theorem 7.1 & Remark 7.2: analytic constant C, exact importance-sampled 4D Monte Carlo,
     8D truncated-box lattice counts, and pre-asymptotic boundary cutoff survival fractions.
  8. Sections 8-9: small pairwise-coprime searches, entry-by-entry verification of both
     Section 8.2 tables + toy DP, and Section 9 (h = 6..20) + toy DP (h = 6..9).
"""
from __future__ import annotations

import math
import random
from itertools import combinations, combinations_with_replacement
from math import gamma, gcd, isqrt, pi


def dp_levels(weights, max_level=1):
    """Exact untruncated DP returning (g_0..g_{max_level}, p_array, minimal).

    Certifies the tail by requiring min(p[end - min(weights) + 1:]) > max_level.
    """
    ws = tuple(sorted(weights))
    m = ws[0]
    end = max(6 * ws[-1], 32)
    while True:
        p = [1] + [0] * end
        minimal = True
        for w in ws:
            if p[w] > 0:
                minimal = False
            for n in range(w, end + 1):
                p[n] += p[n - w]
        if min(p[end - m + 1:]) > max_level:
            g = {}
            for n, c in enumerate(p):
                if c <= max_level:
                    g[c] = n
            g.setdefault(0, -1)
            return g, p, minimal
        end *= 2


def u_ab(A, B, n):
    """Compute u_{A,B}(n) for coprime A, B > 0 and n > 0; None if n not in <A,B>."""
    assert gcd(A, B) == 1 and A > 0 and B > 0 and n > 0
    i = (n * pow(A, -1, B)) % B
    j = (n - i * A) // B
    if j < 0:
        return None
    if j < A:
        return max(i * A, j * B)
    return A * B


def check_gluing_partition(a, b, c, d):
    """Return (F, g1, disc) if (a,b)|(c,d) is a gluing, else None."""
    P = gcd(a, b)
    Q = gcd(c, d)
    if gcd(P, Q) != 1:
        return None
    al, be = a // P, b // P
    ga, de = c // Q, d // Q
    u1 = u_ab(al, be, Q)
    u2 = u_ab(ga, de, P)
    if u1 is None or u2 is None:
        return None
    F1 = al * be - al - be
    F2 = ga * de - ga - de
    F = P * F1 + Q * F2 + P * Q
    g1 = P * (F1 + u1) + Q * (F2 + u2)
    disc = P * Q - P * u1 - Q * u2
    assert F - g1 == disc
    return F, g1, disc


def all_gluings(weights):
    a, b, c, d = weights
    res = []
    for part in (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))):
        out = check_gluing_partition(part[0][0], part[0][1], part[1][0], part[1][1])
        if out is not None:
            res.append((part, out))
    return res


def test_classification_and_bruteforce():
    print("=== 1. Classification, boundary cases, and exhaustive brute force ===")
    edge_cases = [
        (1, 1, 1, 1),
        (1, 1, 1, 2),
        (1, 1, 2, 3),
        (1, 2, 1, 3),
        (1, 2, 3, 5),
        (2, 2, 2, 3),
        (2, 2, 3, 3),
        (2, 3, 2, 3),
        (2, 3, 4, 6),
        (4, 5, 8, 10),
        (6, 6, 10, 15),
        (10, 15, 32, 48),
        (24, 26, 36, 39),
        (28, 30, 105, 168),
        (9, 11, 13, 14),
        (8, 17, 23, 35),
    ]
    multi_gluing = 0
    for w in edge_cases:
        assert gcd(*w) == 1
        g, _, _ = dp_levels(w, 1)
        gl = all_gluings(w)
        if len(gl) >= 2:
            multi_gluing += 1
        for _, (F, g1, disc) in gl:
            assert (F, g1) == (g[0], g[1])
            assert F - g1 == disc
        if g[0] > g[1]:
            assert any(disc > 0 for _, (_, _, disc) in gl)
        else:
            assert all(disc <= 0 for _, (_, _, disc) in gl)

    g_10, _, min_10 = dp_levels((10, 15, 32, 48), 1)
    assert min_10 and g_10[0] == 101 and g_10[1] == 99
    g_24, _, min_24 = dp_levels((24, 26, 36, 39), 1)
    assert min_24 and g_24[0] == 181 and g_24[1] == 175
    g_28, _, min_28 = dp_levels((28, 30, 105, 168), 1)
    assert (not min_28) and g_28[0] == 467 and g_28[1] == 425
    print(f"  [PASS] All {len(edge_cases)} explicit boundary cases ({multi_gluing} with >=2 gluings) and literature examples.")

    # Fast certified DP reusing prefix tables for (a, b) and (a, b, c)
    def dp_level1_from_prefix(p3, a, d, max_idx):
        """Given p3[0..max_idx] for (a, b, c), add generator d and return (g0, g1, d_is_new) or None if buffer too small."""
        d_is_new = (p3[d] == 0)
        lim = min(max_idx, max(7 * d, 48))
        p = p3[:lim + 1]
        for n in range(d, lim + 1):
            p[n] += p[n - d]
        # Certified tail: last `a` entries all >= 2
        if min(p[lim - a + 1:]) < 2:
            if lim == max_idx:
                return None
            p = p3[:]
            for n in range(d, max_idx + 1):
                p[n] += p[n - d]
            if min(p[max_idx - a + 1:]) < 2:
                return None
            lim = max_idx
        g0 = -1
        g1 = -1
        for n in range(lim, -1, -1):
            c = p[n]
            if c == 0:
                if g0 < 0:
                    g0 = n
            elif c == 1:
                if g1 < 0:
                    g1 = n
            if g0 >= 0 and g1 >= 0:
                break
        return g0, g1, d_is_new

    def build_prefix(ws, max_idx):
        p = [1] + [0] * max_idx
        for w in ws:
            for n in range(w, max_idx + 1):
                p[n] += p[n - w]
        return p

    prim_cnt = 0
    irred_cnt = 0
    rev_cnt = 0
    multi_glue = 0
    irred_revs = []
    BUF40 = 420
    for a in range(1, 41):
        p1 = build_prefix((a,), BUF40)
        for b in range(a, 41):
            min_ab = (p1[b] == 0)
            p2 = p1[:]
            for n in range(b, BUF40 + 1):
                p2[n] += p2[n - b]
            for c in range(b, 41):
                min_abc = min_ab and (p2[c] == 0)
                p3 = p2[:]
                for n in range(c, BUF40 + 1):
                    p3[n] += p3[n - c]
                g_abc = gcd(a, b, c)
                for d in range(c, 41):
                    if gcd(g_abc, d) != 1:
                        continue
                    prim_cnt += 1
                    res = dp_level1_from_prefix(p3, a, d, BUF40)
                    if res is None:
                        g, _, minimal = dp_levels((a, b, c, d), 1)
                        g0, g1 = g[0], g[1]
                    else:
                        g0, g1, d_is_new = res
                        minimal = min_abc and d_is_new
                    if minimal:
                        irred_cnt += 1
                    gl = all_gluings((a, b, c, d))
                    if len(gl) >= 2:
                        multi_glue += 1
                    for _, (F, g1_gl, disc) in gl:
                        assert (F, g1_gl) == (g0, g1)
                    if g0 > g1:
                        rev_cnt += 1
                        assert len(gl) >= 1 and all(disc > 0 for _, (_, _, disc) in gl)
                        if minimal:
                            irred_revs.append(((a, b, c, d), g0, g1))
    assert prim_cnt == 112469
    assert irred_revs == [((24, 26, 36, 39), 181, 175)]
    print(
        f"  [PASS] Exhaustive DP over all {prim_cnt} primitive weakly-increasing 4-tuples in [1,40]: "
        f"irred={irred_cnt}, rev={rev_cnt}, multi-gluing={multi_glue}, irred_rev={len(irred_revs)}."
    )

    irred_52 = 0
    irred_rev_52 = []
    pw_52 = 0
    BUF52 = 520
    for a in range(2, 50):
        p1 = build_prefix((a,), BUF52)
        for b in range(a + 1, 51):
            if b % a == 0:
                continue
            g_ab = gcd(a, b)
            p2 = p1[:]
            for n in range(b, BUF52 + 1):
                p2[n] += p2[n - b]
            for c in range(b + 1, 52):
                if p2[c] > 0:
                    continue
                p3 = p2[:]
                for n in range(c, BUF52 + 1):
                    p3[n] += p3[n - c]
                g_abc = gcd(g_ab, c)
                pw_abc = (g_ab == 1 and gcd(a, c) == 1 and gcd(b, c) == 1)
                for d in range(c + 1, 53):
                    if p3[d] > 0 or gcd(g_abc, d) != 1:
                        continue
                    irred_52 += 1
                    res = dp_level1_from_prefix(p3, a, d, BUF52)
                    if res is None:
                        g, _, minimal = dp_levels((a, b, c, d), 1)
                        assert minimal
                        g0, g1 = g[0], g[1]
                    else:
                        g0, g1, d_is_new = res
                        assert d_is_new
                    is_pw = pw_abc and gcd(a, d) == 1 and gcd(b, d) == 1 and gcd(c, d) == 1
                    if is_pw:
                        pw_52 += 1
                        assert g1 > g0
                    gl = all_gluings((a, b, c, d))
                    for _, (F, g1_gl, disc) in gl:
                        assert (F, g1_gl) == (g0, g1)
                    if g0 > g1:
                        assert gl and gl[0][1][2] == g0 - g1
                        irred_rev_52.append(((a, b, c, d), g0, g1))
    assert irred_52 == 98656 and pw_52 == 13782
    for M in range(39, 53):
        N = M // 3
        cands = [(w, F - g1) for (w, F, g1) in irred_rev_52 if w[-1] <= M]
        max_gap = max(gap for _, gap in cands)
        argmax = [w for w, gap in cands if gap == max_gap]
        assert max_gap == N * N - 13 * N + 6
        assert argmax == [(2 * N - 2, 2 * N, 3 * N - 3, 3 * N)]
    print(
        f"  [PASS] Exhaustive DP over all {irred_52} primitive irredundant 4-tuples in [2,52]: "
        f"pairwise={pw_52} (0 reversals), reversals={len(irred_rev_52)}, unique extremizer verified for M=39..52."
    )


def test_extremal_up_to_M150():
    print("=== 2. Exhaustive extremal & minimum-entry check via gluings up to M=150 ===")
    M_MAX = 150
    max_PQ = M_MAX // 3
    opts = {}
    for n in range(1, max_PQ + 1):
        lst = []
        if n >= 5:
            for be in range(3, M_MAX // 2 + 1):
                for al in range(2, be):
                    if gcd(al, be) != 1:
                        continue
                    u = u_ab(al, be, n)
                    if u is not None and u < n:
                        lst.append((u, al, be))
        opts[n] = lst

    all_revs = []
    min_entry_overall = (10**9, None)
    for P in range(5, max_PQ + 1):
        for Q in range(P + 1, max_PQ + 1):
            if gcd(P, Q) != 1:
                continue
            for u1, al, be in opts[Q]:
                if P * be > M_MAX:
                    continue
                for u2, ga, de in opts[P]:
                    if Q * de > M_MAX:
                        continue
                    disc = P * Q - P * u1 - Q * u2
                    if disc > 0:
                        w = tuple(sorted((P * al, P * be, Q * ga, Q * de)))
                        all_revs.append((w, disc))
                        if w[0] < min_entry_overall[0]:
                            min_entry_overall = (w[0], w)

    assert len(all_revs) == 4142
    for M in range(39, M_MAX + 1):
        N = M // 3
        cands = [(w, disc) for (w, disc) in all_revs if w[-1] <= M]
        max_disc = max(disc for _, disc in cands)
        winners = sorted(set(w for w, disc in cands if disc == max_disc))
        assert max_disc == N * N - 13 * N + 6
        assert winners == [(2 * N - 2, 2 * N, 3 * N - 3, 3 * N)]
    assert min_entry_overall == (10, (10, 15, 32, 48))
    print(
        f"  [PASS] Checked all {len(all_revs)} irredundant reversal quadruples up to M={M_MAX}: "
        f"sharp bound N^2-13N+6 & unique extremizer for every M=39..{M_MAX}; "
        f"min least entry={min_entry_overall[0]} at {min_entry_overall[1]}."
    )


def test_nonmaximal_pseudofrobenius():
    print("=== 3. Theorem 2.1 on non-maximal pseudo-Frobenius numbers (f < F) ===")
    tested_nonmax = 0
    nopair_nonmax = 0
    for w in combinations(range(5, 28), 4):
        if gcd(*w) != 1:
            continue
        g, p, minimal = dp_levels(w, 1)
        if not minimal:
            continue
        F = g[0]
        pfs = [f for f in range(1, F) if p[f] == 0 and all(p[f + a] > 0 for a in w)]
        for f in pfs:
            tested_nonmax += 1
            has_pair_trade = False
            for k in range(4):
                target = f + w[k]
                rem_idx = [i for i in range(4) if i != k]
                a0, a1, a2 = w[rem_idx[0]], w[rem_idx[1]], w[rem_idx[2]]
                reps = []
                for x0 in range(target // a0 + 1):
                    r1 = target - x0 * a0
                    for x1 in range(r1 // a1 + 1):
                        r2 = r1 - x1 * a1
                        if r2 % a2 == 0:
                            reps.append((x0, x1, r2 // a2))
                for rA, rB in combinations(reps, 2):
                    if sum(1 for u, v in zip(rA, rB) if u != v) == 2:
                        has_pair_trade = True
                        break
                if has_pair_trade:
                    break
            if not has_pair_trade:
                nopair_nonmax += 1
                assert g[1] > f
        if nopair_nonmax >= 500:
            break
    assert nopair_nonmax == 501
    print(f"  [PASS] Tested {tested_nonmax} non-maximal pseudo-Frobenius gaps; all {nopair_nonmax} satisfying NoPair had g1 > f.")


def test_prop_initial_and_sharpness():
    print("=== 4. Proposition 6.2 & sharpness of P > 6J + 1 ===")
    for J in range(1, 5):
        P_bad = 6 * J + 1
        Q_bad = P_bad + 1
        g_bad, _, _ = dp_levels((2 * P_bad, 3 * P_bad, 2 * Q_bad, 3 * Q_bad), J)
        assert g_bad[J] != 7 * P_bad + (6 * J + 1) * Q_bad

        P_ok = 6 * J + 2
        for Q_ok in (P_ok + 1, 2 * P_ok + 1):
            if gcd(P_ok, Q_ok) != 1:
                continue
            g_ok, _, minimal = dp_levels((2 * P_ok, 3 * P_ok, 2 * Q_ok, 3 * Q_ok), J)
            assert minimal
            assert g_ok[0] == P_ok * Q_ok + P_ok + Q_ok
            for j in range(1, J + 1):
                assert g_ok[j] == 7 * P_ok + (6 * j + 1) * Q_ok
    print("  [PASS] Proposition 6.2 verified for J=1..4 at P=6J+2; sharp failure confirmed at P=6J+1.")


def test_asymptotics_constant():
    print("=== 5. Theorem 7.1 analytic constant C & Remark 7.2 pre-asymptotic cutoffs ===")
    zeta2 = pi * pi / 6.0
    B_third = gamma(1 / 3) ** 2 / gamma(2 / 3)
    C_paper = (27.0 / (128.0 * zeta2 ** 3)) * (9.0 * 2.0 ** (-2 / 3) + 1.5 * B_third)
    assert f"{C_paper:.12f}" == "0.645461113124"
    print(f"  Analytic constant C = {C_paper:.12f}")

    def phi_fn(x, y):
        return max(x, y) / (x + y) if y < 1.0 else 1.0 / (x + y)

    rng = random.Random(20261215)
    N_MC = 400_000
    hits = 0
    for _ in range(N_MC):
        x = rng.random() ** 1.5
        y = x * (rng.random() ** -3.0 - 1.0)
        z = rng.random() ** 1.5
        w = z * (rng.random() ** -3.0 - 1.0)
        if phi_fn(x, y) + phi_fn(z, w) < 1.0:
            hits += 1
    I_mc = 20.25 * (hits / N_MC)
    C_mc = (27.0 / (128.0 * zeta2 ** 3)) * I_mc
    stderr_C = (27.0 / (128.0 * zeta2 ** 3)) * 20.25 * math.sqrt((hits / N_MC) * (1 - hits / N_MC) / N_MC)
    assert abs(C_mc - C_paper) < 4 * stderr_C
    print(f"  [PASS] Exact-importance 4D MC (N={N_MC}): C = {C_mc:.6f} +/- {3 * stderr_C:.6f} (3-sigma).")

    N_MC8 = 250_000
    w_sum = 0.0
    w_sq = 0.0
    for _ in range(N_MC8):
        be = 0.5 + 0.5 * rng.random()
        de = 0.5 + 0.5 * rng.random()
        al = be * rng.random()
        i = be * rng.random()
        ga = de * rng.random()
        k = de * rng.random()
        j = 4.0 * rng.random()
        l = 4.0 * rng.random()
        Q = al * i + be * j
        P = ga * k + de * l
        if P * be <= 1.0 and Q * de <= 1.0:
            if phi_fn(i / be, j / al) + phi_fn(k / de, l / ga) < 1.0:
                wt = 4.0 * be * be * de * de
                w_sum += wt
                w_sq += wt * wt
    vol_trunc = w_sum / N_MC8
    se_trunc = math.sqrt((w_sq / N_MC8 - vol_trunc ** 2) / N_MC8)
    print(f"  8D truncated box [0.5,1]^2 vol(Omega_trunc) = {vol_trunc:.6f} +/- {3 * se_trunc:.6f}")

    prev_raw = 0.0
    for H in (10, 14, 18):
        M = H ** 3
        lo_b = (H + 1) // 2
        hi_b = H
        by_be_all = {}
        by_be_gcd = {}
        for be in range(lo_b, hi_b + 1):
            all_list = []
            gcd_list = []
            max_Q = M // lo_b
            for al in range(2, be):
                cop = (gcd(al, be) == 1)
                for i in range(0, be):
                    max_j = (max_Q - al * i) // be
                    for j in range(0, max_j + 1):
                        Q = al * i + be * j
                        if Q == 0:
                            continue
                        ph = phi_fn(i / be, j / al)
                        if ph < 1.0:
                            all_list.append((ph, Q))
                            if cop:
                                gcd_list.append((ph, Q))
            all_list.sort()
            gcd_list.sort()
            by_be_all[be] = all_list
            by_be_gcd[be] = gcd_list

        raw_cnt = 0
        gcd_cnt = 0
        for be in range(lo_b, hi_b + 1):
            for de in range(lo_b, hi_b + 1):
                limQ = M // de
                limP = M // be
                L1 = [ph for ph, Q in by_be_all[be] if Q <= limQ]
                L2 = [ph for ph, P in by_be_all[de] if P <= limP]
                j_ptr = len(L2) - 1
                for ph1 in L1:
                    while j_ptr >= 0 and ph1 + L2[j_ptr] >= 1.0 - 1e-15:
                        j_ptr -= 1
                    raw_cnt += j_ptr + 1
                if H <= 14:
                    G1 = [(ph, Q) for ph, Q in by_be_gcd[be] if Q <= limQ]
                    G2 = [(ph, P) for ph, P in by_be_gcd[de] if P <= limP]
                    j_ptr = len(G2) - 1
                    for ph1, Q in G1:
                        while j_ptr >= 0 and ph1 + G2[j_ptr][0] >= 1.0 - 1e-15:
                            j_ptr -= 1
                        for idx in range(j_ptr + 1):
                            if gcd(Q, G2[idx][1]) == 1:
                                gcd_cnt += 1
        raw_ratio = raw_cnt / (H ** 8)
        assert raw_ratio > prev_raw and raw_ratio < vol_trunc
        prev_raw = raw_ratio
        if H <= 14:
            gcd_ratio = gcd_cnt / (H ** 8)
            print(f"    H={H:2d} (M={M:4d}): raw/H^8={raw_ratio:.6f}, gcd/H^8={gcd_ratio:.6f} (target vol/zeta(2)^3={vol_trunc/zeta2**3:.6f})")
        else:
            print(f"    H={H:2d} (M={M:4d}): raw/H^8={raw_ratio:.6f} (target vol={vol_trunc:.6f})")

    print("  Pre-asymptotic continuous survival fractions (Remark 7.2):")
    prev_frac = 0.0
    for M_test in (480, 5000, 10**6, 10**9):
        Ht = M_test ** (1 / 3)
        hits_all = 0
        hits_cut = 0
        for _ in range(100_000):
            x = rng.random() ** 1.5
            y = x * (rng.random() ** -3.0 - 1.0)
            z = rng.random() ** 1.5
            w = z * (rng.random() ** -3.0 - 1.0)
            if phi_fn(x, y) + phi_fn(z, w) >= 1.0:
                continue
            hits_all += 1
            u = rng.random() ** 1.5
            v = rng.random() ** 1.5
            b = (rng.random() ** 0.75) / (u * (x + y))
            d = (rng.random() ** 0.75) / (v * (z + w))
            be = (b ** (2 / 3)) * (d ** (-1 / 3))
            de = (b ** (-1 / 3)) * (d ** (2 / 3))
            al = u * be
            ga = v * de
            Q = u * be * be * (x + y)
            P = v * de * de * (z + w)
            if (
                al >= 2.0 / Ht and ga >= 2.0 / Ht
                and be >= 3.0 / Ht and de >= 3.0 / Ht
                and P >= 5.0 / (Ht * Ht) and Q >= 5.0 / (Ht * Ht)
                and (be - al) >= 1.0 / Ht and (de - ga) >= 1.0 / Ht
            ):
                hits_cut += 1
        frac = hits_cut / hits_all
        assert frac > prev_frac
        prev_frac = frac
        print(f"    M={M_test:10d} (H={Ht:7.2f}): survival={frac:.4f} -> est C_eff={C_paper * frac:.5f}")


def test_pairwise_coprime_and_tables():
    print("=== 6. Sections 8-9: Pairwise coprime reversals, tables, and h = 6..20 ===")
    g_9111314, _, min_9 = dp_levels((9, 11, 13, 14), 2)
    assert min_9 and g_9111314[0] == 30 and g_9111314[1] == 43 and g_9111314[2] == 41

    pw4_rev1 = []
    for w in combinations(range(2, 15), 4):
        if not all(gcd(x, y) == 1 for x, y in combinations(w, 2)):
            continue
        g, _, minimal = dp_levels(w, 2)
        if minimal and 1 in g and 2 in g and g[1] > g[2]:
            pw4_rev1.append((w, g[0], g[1], g[2]))
    assert pw4_rev1 == [((9, 11, 13, 14), 30, 43, 41)]

    g_5, _, min_5 = dp_levels((9, 10, 11, 13, 17), 1)
    assert min_5 and g_5[0] == 25 and g_5[1] == 24
    print(f"  [PASS] Small pairwise-coprime checks: unique h=4 <=14 is {pw4_rev1[0]}; h=5 witness (9,10,11,13,17) verified.")

    expected_m13 = {
        0: [(0, 0), (2, 0), (3, -13)],
        1: [(1, 1), (3, 1), (4, -12)],
        2: [(2, 2), (4, 2), (5, -11)],
        3: [(3, 3), (4, -10), (5, -23)],
        4: [(3, -9), (4, -22), (4, 4)],
        5: [(2, -8), (3, -21), (4, -8)],
        6: [(1, -7), (3, -7), (4, -20)],
        7: [(2, -6), (4, -6), (5, -19)],
        8: [(3, -5), (5, -5), (5, -5)],
        9: [(4, -4), (4, -4), (5, -17)],
        10: [(3, -3), (4, -16), (5, -29)],
        11: [(2, -2), (3, -15), (4, -28)],
        12: [(1, -1), (2, -14), (3, -1)],
    }
    expected_m11 = {
        0: [(0, 0), (2, -11)],
        1: [(1, 1), (3, -21)],
        2: [(1, -9), (2, 2)],
        3: [(2, -8), (2, -8)],
        4: [(2, -18), (3, -18)],
        5: [(1, -6), (3, -17)],
        6: [(2, -5), (3, -27)],
        7: [(2, -15), (2, -4)],
        8: [(3, -14), (3, -14)],
        9: [(1, -2), (3, -24)],
        10: [(2, -12), (2, -1)],
    }
    for m, R, kmax, need, exp_tbl in [
        (13, (-7, -1, 1), 6, 3, expected_m13),
        (11, (-9, -6, -2, 1), 4, 2, expected_m11),
    ]:
        by_res = {r: [] for r in range(m)}
        for k in range(kmax + 1):
            for ms in combinations_with_replacement(R, k):
                s = sum(ms)
                by_res[s % m].append((k, s))
        for r in range(m):
            by_res[r].sort()
            assert by_res[r][:need] == exp_tbl[r]
        t = 21 * m
        toy = [m] + [t + z for z in R]
        g_toy, _, _ = dp_levels(toy, need - 1)
        if m == 13:
            assert g_toy[1] == 5 * t - 5 - 13 and g_toy[2] == 5 * t - 11 - 13
        else:
            assert g_toy[0] == 3 * t - 14 - 11 and g_toy[1] == 3 * t - 17 - 11
    print("  [PASS] Both Section 8.2 tables (39 + 22 entries) verified entry-by-entry + toy DP checks.")

    checked_large = 0
    for h in range(6, 21):
        b = h - 4
        primes_in_range = [
            m for m in range(2 * h + 1, 4 * h - 10, 2)
            if m >= 2 and all(m % d for d in range(2, isqrt(m) + 1))
        ]
        assert primes_in_range
        for m in primes_in_range[:2]:
            r = (m - 1) // 2
            assert b + 4 <= r <= 2 * b + 2
            R = [-1] + list(range(1, b + 1)) + [r - 1, r]
            assert len(R) == h - 1 and max(R) - min(R) < m
            by_res = [[] for _ in range(m)]
            for k in range(4):
                for ms in combinations_with_replacement(R, k):
                    s = sum(ms)
                    by_res[s % m].append((k, s))
            for row in by_res:
                row.sort()
                assert len(row) >= 2
            g0_pair = max(row[0] for row in by_res)
            g1_pair = max(row[1] for row in by_res if row[1] > row[0])
            assert g0_pair == (3, 2 * r - 3)
            assert g1_pair == (3, r + b)
            if h <= 9:
                t = 21 * m
                toy = [m] + [t + z for z in R]
                g_toy, _, _ = dp_levels(toy, 1)
                assert g_toy[0] == 3 * t + (2 * r - 3) - m
                assert g_toy[1] == 3 * t + (r + b) - m
            checked_large += 1
    print(f"  [PASS] Section 9 verified for h=6..20 ({checked_large} prime choices, plus toy DP for h=6..9).")


def main():
    test_classification_and_bruteforce()
    test_extremal_up_to_M150()
    test_nonmaximal_pseudofrobenius()
    test_prop_initial_and_sharpness()
    test_asymptotics_constant()
    test_pairwise_coprime_and_tables()
    print("\nALL VERIFICATION CHECKS FOR four.tex PASSED.")


if __name__ == "__main__":
    main()
