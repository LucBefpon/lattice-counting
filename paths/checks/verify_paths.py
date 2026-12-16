#!/usr/bin/env python3
"""
Deterministic exact-arithmetic verification suite for
"A single positive quadratic equation on a path" (paper/paths.tex).

Uses only the Python 3 standard library. Emits 100% deterministic output
with no wall-clock timestamps or environment-dependent paths.
"""

from __future__ import annotations

import itertools
import math
import random
from fractions import Fraction


def bits(n: int) -> int:
    assert n >= 1
    return n.bit_length()


def is_prime_det(n: int) -> bool:
    """Deterministic Miller-Rabin for n < 3.317e24; 42-base deterministic-seed MR above."""
    if n < 2:
        return False
    small_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for p in small_primes:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    bases = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    if n >= 3317044064679887385961981:
        rng = random.Random(1234567 + (n & 0xFFFFFFFF))
        bases = bases + [rng.randrange(41, min(n - 2, 10**9)) for _ in range(30)]
    for a in bases:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def primes_above(bound: int, count: int) -> list[int]:
    out = []
    cand = max(2, bound + 1)
    while len(out) < count:
        if is_prime_det(cand):
            out.append(cand)
        cand += 1
    return out


def least_power_gt(p: int, bound: int) -> tuple[int, int]:
    """Return (p^k, k) with k >= 1 minimal such that p^k > bound."""
    val = p
    k = 1
    while val <= bound:
        val *= p
        k += 1
    return val, k


def ceil_div(num: int, den: int) -> int:
    assert den > 0
    return -((-num) // den)


def crt_two(a1: int, m1: int, a2: int, m2: int) -> tuple[int, int]:
    assert math.gcd(m1, m2) == 1
    inv = pow(m1, -1, m2)
    t = ((a2 - a1) * inv) % m2
    return (a1 + m1 * t) % (m1 * m2), m1 * m2


def crt_list(rems: list[int], mods: list[int]) -> tuple[int, int]:
    r, m = 0, 1
    for a, mod in zip(rems, mods):
        r, m = crt_two(r, m, a % mod, mod)
    return r, m


def check_width_bound(weights: list[int], P: int) -> None:
    mx, mn = max(weights), min(weights)
    assert P * mx < (P + 1) * mn, f"Width bound failed: max={mx}, min={mn}, P={P}"


def check_pairwise_coprime(nums: list[int]) -> None:
    for i in range(len(nums)):
        for j in range(i + 1, len(nums)):
            g = math.gcd(nums[i], nums[j])
            assert g == 1, f"Not coprime: gcd({nums[i]}, {nums[j]}) = {g}"


def check_all_odd(nums: list[int]) -> None:
    for x in nums:
        assert x > 0 and x % 2 == 1, f"Not positive odd: {x}"


# =====================================================================
# SECTION 2: lem:markers and base-10 3SAT -> Subset Sum
# =====================================================================

def markers(weights: list[int], T: int) -> list[int]:
    W = sum(weights)
    assert 0 <= T <= W
    assert all(w > 0 for w in weights)
    return [4 * w for w in weights] + [1 - 4 * T, 1 - 4 * (W - T)]


def verify_suite_1_markers_and_base10() -> None:
    print("[Suite 1] Section 2: lem:markers and base-10 3SAT-to-SubsetSum")
    cases = [
        ([], 0),
        ([1], 0),
        ([1], 1),
        ([5], 0),
        ([5], 3),
        ([5], 5),
        ([1, 1, 1, 1], 0),
        ([1, 1, 1, 1], 2),
        ([1, 1, 1, 1], 4),
        ([2, 4, 6], 5),
        ([2, 3, 5, 7, 11], 10),
        ([2, 3, 5, 7, 11], 15),
        ([1, 2, 3, 4, 5, 6], 10),
    ]
    for weights, T in cases:
        n = len(weights)
        W = sum(weights)
        a = markers(weights, T)
        m = n + 2
        assert len(a) == m
        assert sum(a) == 2
        assert sum(abs(x) for x in a) <= 8 * W + 2
        src_sols = [
            mask
            for mask in range(1 << n)
            if sum(weights[i] for i in range(n) if (mask >> i) & 1) == T
        ]
        zero_sets = []
        two_sets = []
        one_sets = []
        one_with_first = []
        for mask in range(1 << m):
            s = sum(a[i] for i in range(m) if (mask >> i) & 1)
            if s == 0:
                zero_sets.append(mask)
            elif s == 2:
                two_sets.append(mask)
            elif s == 1:
                one_sets.append(mask)
                if (mask >> n) & 1:
                    assert not ((mask >> (n + 1)) & 1)
                    one_with_first.append(mask & ((1 << n) - 1))
        assert zero_sets == [0]
        assert two_sets == [(1 << m) - 1]
        assert len(one_sets) == 2 * len(src_sols)
        full = (1 << m) - 1
        for mask in one_sets:
            assert (full ^ mask) in one_sets
            assert (((mask >> n) & 1) + (((full ^ mask) >> n) & 1)) == 1
        assert sorted(one_with_first) == sorted(src_sols)

    # Base-10 parsimonious 3SAT -> Subset Sum (clauses of size 1..3)
    cnf_tests = [
        (1, [[(0, True)]]),
        (1, [[(0, True)], [(0, False)]]),
        (2, [[(0, True), (1, True)], [(0, False), (1, True)]]),
        (
            3,
            [
                [(0, True), (1, False), (2, True)],
                [(0, False), (1, True)],
                [(2, True)],
                [(0, True), (1, True), (2, False)],
            ],
        ),
        (
            3,
            [
                [(2, False), (0, True)],
                [(2, False), (1, True)],
                [(2, True), (0, False), (1, False)],
                [(2, True)],
            ],
        ),
        (2, [[(0, True), (0, False), (1, True)], [(1, True), (1, True)]]),
    ]
    for nv, clauses in cnf_tests:
        nc = len(clauses)
        sat_count = 0
        for assign in range(1 << nv):
            ok = True
            for cl in clauses:
                if not any((((assign >> v) & 1) == (1 if pos else 0)) for v, pos in cl):
                    ok = False
                    break
            if ok:
                sat_count += 1
        items = []
        col_sums = [0] * (nv + nc)
        for v in range(nv):
            for val in (0, 1):
                digits = [0] * (nv + nc)
                digits[v] = 1
                for ci, cl in enumerate(clauses):
                    for lv, pos in cl:
                        if lv == v and ((val == 1) == pos):
                            digits[nv + ci] += 1
                w = sum(d * (10**k) for k, d in enumerate(digits))
                assert w > 0
                items.append(w)
                for k, d in enumerate(digits):
                    col_sums[k] += d
        for ci in range(nc):
            for slack in (1, 2):
                w = slack * (10 ** (nv + ci))
                items.append(w)
                col_sums[nv + ci] += slack
        assert max(col_sums) <= 6, f"Column sum exceeded 6: {col_sums}"
        target_digits = [1] * nv + [4] * nc
        T = sum(d * (10**k) for k, d in enumerate(target_digits))
        W = sum(items)
        assert 0 <= T <= W
        ss_count = 0
        for mask in range(1 << len(items)):
            s = sum(items[i] for i in range(len(items)) if (mask >> i) & 1)
            if s == T:
                ss_count += 1
        assert ss_count == sat_count, f"Parsimony failed: sat={sat_count}, ss={ss_count}"

    print(
        f"  PASS: {len(cases)} lem:markers edge cases and {len(cnf_tests)} base-10 3SAT parsimony checks."
    )


# =====================================================================
# SECTION 2.1: lem:orient (and Lean Frame/Record invariants)
# =====================================================================

def construct_orient(
    weights: list[int],
    T: int,
    l: int = 1,
    r: int = 3,
    primes: list[int] | None = None,
    D_factor: int = 1,
) -> dict:
    n = len(weights)
    m = n + 2
    W = sum(weights)
    a = markers(weights, T)
    assert l >= 1 and r > 1 and l < r and l % 2 == 1 and r % 2 == 1 and math.gcd(l, r) == 1
    if primes is None:
        primes = []
        cand = 5
        while len(primes) < m:
            if is_prime_det(cand) and (l * r) % cand != 0:
                primes.append(cand)
            cand += 2
    assert len(primes) == m and len(set(primes)) == m
    for p in primes:
        assert p > 3 and is_prime_det(p) and (l * r) % p != 0

    D = 100 * D_factor * (W + 1)
    J = 2 * l * r
    q = []
    exps = []
    for p in primes:
        qi, ki = least_power_gt(p, 1000 * m * D * J)
        q.append(qi)
        exps.append(ki)
    b = 1
    for qi in q:
        b *= qi

    s = []
    for i in range(m):
        if i < n:
            rem = 0
        elif i == n:
            rem = (2 * r) % J
        else:
            rem = (2 * l) % J
        lb = ceil_div(q[i] * a[i], D)
        delta = (rem - lb) % J
        cand0 = lb + delta
        cand1 = cand0 + J
        if cand0 % primes[i] != 0:
            si = cand0
        else:
            assert cand1 % primes[i] != 0
            si = cand1
        assert 0 <= D * si - q[i] * a[i] < 2 * J * D
        assert math.gcd(si, primes[i]) == 1
        assert si % 2 == 0
        s.append(si)

    h = [s[i] * (b // q[i]) for i in range(m)]
    C = sum(h)

    # Verify all properties of lem:orient and Lean PathSum.Frame / PathSum.Record
    assert b > 0 and b % 2 == 1
    assert C > 0 and C % 2 == 0
    assert math.gcd(b, C) == 1
    assert math.gcd(b, l * r) == 1
    assert 0 < 2 * C < b < C * C
    assert b > D * D
    assert 2 * b <= D * C < 3 * b
    assert 2 * sum(abs(hi) for hi in h) < b

    errors = [D * h[i] - b * a[i] for i in range(m)]
    assert all(0 <= err for err in errors)
    e_max = max(errors)
    assert m * e_max < b
    assert 500 * m * e_max < b
    for i in range(n):
        assert h[i] % r == 0 and h[i] % l == 0
    assert h[n] % r == 0
    assert h[n + 1] % l == 0
    assert h[n + 1] % r != 0
    for i in range(m):
        for j in range(m):
            if i != j:
                assert h[j] % q[i] == 0

    return {
        "weights": weights,
        "T": T,
        "n": n,
        "m": m,
        "W": W,
        "a": a,
        "l": l,
        "r": r,
        "primes": primes,
        "q": q,
        "exps": exps,
        "D": D,
        "J": J,
        "b": b,
        "s": s,
        "h": h,
        "C": C,
        "e_max": e_max,
    }


def forward_oriented(data: dict, subset_indices: list[int]) -> int:
    h = data["h"]
    n = data["n"]
    return h[n] + sum(h[i] for i in subset_indices)


def backward_oriented(data: dict, Y: int) -> list[int]:
    q = data["q"]
    n = data["n"]
    assert (Y % q[n]) != 0
    assert (Y % q[n + 1]) == 0
    return [i for i in range(n) if (Y % q[i]) != 0]


def verify_suite_2_orient() -> None:
    print("[Suite 2] Section 2.1: lem:orient, CRT roots, and Lean Frame/Record invariants")
    test_cases = [
        ([], 0, 1, 3, 1),
        ([1], 0, 1, 3, 1),
        ([1], 1, 1, 3, 1),
        ([1, 1, 1], 2, 1, 3, 1),
        ([2, 4, 6], 5, 1, 3, 1),
        ([2, 3, 5, 7], 10, 1, 3, 1),
        ([2, 3, 5, 7], 0, 1, 3, 1),
        ([2, 3, 5, 7], 17, 1, 3, 1),
        ([1, 2, 3, 4], 5, 7, 11, 1),
        ([1, 2, 3], 3, 211, 213, 1),
        ([1, 2, 3], 3, 1, 3, 5),
        ([10**12, 2 * 10**12, 3 * 10**12], 3 * 10**12, 1, 3, 1),
    ]
    max_b_bits = 0
    total_subsets_checked = 0
    for weights, T, l, r, dfac in test_cases:
        data = construct_orient(weights, T, l=l, r=r, D_factor=dfac)
        m, n, b, C, D = data["m"], data["n"], data["b"], data["C"], data["D"]
        h, a, q = data["h"], data["a"], data["q"]
        max_b_bits = max(max_b_bits, bits(b))

        src_sols = [
            [i for i in range(n) if (mask >> i) & 1]
            for mask in range(1 << n)
            if sum(weights[i] for i in range(n) if (mask >> i) & 1) == T
        ]
        unoriented_hits = []
        oriented_hits = []
        for mask in range(1 << m):
            total_subsets_checked += 1
            hI = sum(h[i] for i in range(m) if (mask >> i) & 1)
            aI = sum(a[i] for i in range(m) if (mask >> i) & 1)
            assert 0 <= D * hI - b * aI < Fraction(b, 500)
            assert abs(hI) * 2 < b
            assert (0 < hI < C) == (aI == 1)
            assert (hI * (C - hI)) % b == 0
            if 0 < hI < C:
                unoriented_hits.append(hI)
                if hI % r == 0 and (C - hI) % l == 0:
                    oriented_hits.append(hI)

        assert len(unoriented_hits) == 2 * len(src_sols)
        assert len(oriented_hits) == len(src_sols)
        for sol in src_sols:
            Y = forward_oriented(data, sol)
            assert Y in oriented_hits
            assert 0 < Y < C and (Y * (C - Y)) % b == 0 and Y % r == 0 and (C - Y) % l == 0
            assert backward_oriented(data, Y) == sol

        crt_in_open = []
        for mask in range(1 << m):
            rems = [C % q[i] if ((mask >> i) & 1) else 0 for i in range(m)]
            Y, mod = crt_list(rems, q)
            assert mod == b
            if 0 < Y < C:
                crt_in_open.append(Y)
        assert sorted(crt_in_open) == sorted(unoriented_hits)

    print(
        f"  PASS: {len(test_cases)} instances ({total_subsets_checked} subsets, max bits(b)={max_b_bits})."
    )


# =====================================================================
# SECTION 3 & 5: lem:product, thm:four, worked examples, rank-1 matrices
# =====================================================================

def oriented_to_quad(b: int, C: int, l: int, r: int, Y: int) -> tuple[int, int, int, int]:
    assert 0 < Y < C and (Y * (C - Y)) % b == 0 and Y % r == 0 and (C - Y) % l == 0
    V = Y // r
    U = (C - Y) // l
    x = math.gcd(b, U)
    y = math.gcd(b, V)
    assert x * y == b
    a = U // x
    d = V // y
    assert a > 0 and x > 0 and y > 0 and d > 0
    return (a, x, y, d)


def brute_force_path4(c1: int, c2: int, c3: int, N: int) -> list[tuple[int, int, int, int]]:
    sols = []
    max_F = (N - c1 - c3) // c2
    for x in range(1, max_F + 1):
        for y in range(1, max_F // x + 1):
            rem = N - c2 * x * y
            A1 = c1 * x
            A3 = c3 * y
            if A1 + A3 > rem:
                continue
            max_a = (rem - A3) // A1
            for a in range(1, max_a + 1):
                r2 = rem - A1 * a
                if r2 % A3 == 0:
                    d = r2 // A3
                    if d >= 1:
                        sols.append((a, x, y, d))
    return sols


def verify_suite_3_four_and_rank1() -> None:
    print("[Suite 3] Sections 3 & 5: lem:product, thm:four, worked examples, rank-1 matrices")
    # Worked examples from Section 3.1
    A1 = 2**12
    sols1 = brute_force_path4(A1, 1, 3 * A1, 32 * A1 + 35)
    assert sols1 == [], f"Expected 0 solutions for C=32, b=35, got {sols1}"
    A2 = 2**10
    sols2 = brute_force_path4(A2, 1, 3 * A2, 22 * A2 + 35)
    assert sols2 == [(1, 7, 5, 1)], f"Expected [(1,7,5,1)], got {sols2}"

    synthetic_pairs = [(35, 16), (35, 22), (35, 26), (55, 18), (55, 26), (77, 20), (65, 24)]
    for b, C in synthetic_pairs:
        assert math.gcd(b, C) == 1 and math.gcd(b, 3) == 1
        t = bits(C)
        A = 2 ** (2 * t)
        assert b < A and C * C < A
        N = A * C + b
        assert bits(N) == 3 * t
        bf = brute_force_path4(A, 1, 3 * A, N)
        ori = [Y for Y in range(1, C) if (Y * (C - Y)) % b == 0 and Y % 3 == 0]
        mapped = sorted(oriented_to_quad(b, C, 1, 3, Y) for Y in ori)
        assert sorted(bf) == mapped, f"Mismatch for b={b}, C={C}: {bf} vs {mapped}"

    # Full thm:four one-input convention + Section 5 rank-1 matrix bijection
    ss_cases = [([], 0), ([1], 0), ([1], 1), ([2, 3, 5], 5), ([1, 1, 2, 3], 4), ([2, 4, 6], 5)]
    max_N_bits = 0
    for weights, T in ss_cases:
        data = construct_orient(weights, T, l=1, r=3)
        b, C = data["b"], data["C"]
        t = bits(C)
        A = 2 ** (2 * t)
        N = A * C + b
        max_N_bits = max(max_N_bits, bits(N))
        assert b < A and C * C < A
        assert bits(N) == 3 * t
        t_rec = bits(N) // 3
        assert t_rec == t and 2 ** (2 * t_rec) == A
        n = len(weights)
        src_sols = [
            [i for i in range(n) if (mask >> i) & 1]
            for mask in range(1 << n)
            if sum(weights[i] for i in range(n) if (mask >> i) & 1) == T
        ]
        seen_quads = set()
        seen_mats = set()
        for sol in src_sols:
            Y = forward_oriented(data, sol)
            a, x, y, d = oriented_to_quad(b, C, 1, 3, Y)
            U, F, V = a * x, x * y, y * d
            assert A * U + F + 3 * A * V == N
            assert backward_oriented(data, 3 * V) == sol
            seen_quads.add((a, x, y, d))
            # Section 5: rank-1 positive 2x2 matrix [[U, UV/F], [F, V]]
            assert (U * V) % F == 0
            X12 = (U * V) // F
            assert X12 == a * d
            assert 1 <= X12 <= N * N
            assert A * U + F + 3 * A * V == N
            seen_mats.add((U, X12, F, V))
        assert len(seen_quads) == len(src_sols)
        assert len(seen_mats) == len(src_sols)

    print(
        f"  PASS: 2 worked examples, {len(synthetic_pairs)} brute-force (b,C) pairs, "
        f"{len(ss_cases)} full thm:four + rank-1 encodings (max bits(N)={max_N_bits})."
    )


# =====================================================================
# SECTION 4: lem:one, narrow d=4 (§4.1), coprime d=5 (§4.2)
# =====================================================================

def apply_lem_one(g: list[int], L: int, K: int, R: int, P: int) -> tuple[list[int], int]:
    s = len(g)
    assert len(set(g)) == s
    assert all(0 <= gi <= R for gi in g)
    assert L > 0 and 0 <= K <= R * L
    assert all(K != L * gi for gi in g)
    assert P >= 1
    E = 2
    for i in range(s):
        for j in range(i + 1, s):
            E *= abs(g[i] - g[j])
    for i in range(s):
        E *= abs(L * g[i] - K)
    B = (L + 1 + P) * R + K + 1
    c = [1 + E * (B + gi) for gi in g]
    N = (1 + E * B) * L + E * K
    check_all_odd(c)
    assert N % 2 == L % 2
    check_pairwise_coprime(c + [N])
    check_width_bound(c, P)
    return c, N


def verify_suite_4_close() -> None:
    print("[Suite 4] Section 4: thm:close (lem:one, narrow d=4, pairwise-coprime d=5)")
    lem_one_cases = [
        ([0, 2, 1], 5, 7, 2, 1),
        ([0, 2, 1], 7, 9, 2, 10),
        ([1, 5, 3, 0], 5, 19, 5, 3),
        ([0, 4, 2], 9, 12, 4, 100),
    ]
    for g, L, K, R, P in lem_one_cases:
        c, N = apply_lem_one(g, L, K, R, P)
        s = len(g)
        assert N // min(c) == L
        sols_row = []
        sols_sys = []
        for z in itertools.product(range(L + 2), repeat=s):
            if sum(ci * zi for ci, zi in zip(c, z)) == N:
                sols_row.append(z)
            if sum(z) == L and sum(gi * zi for gi, zi in zip(g, z)) == K:
                sols_sys.append(z)
        assert sols_row == sols_sys

    # Section 4.1: Narrow d=4
    d4_count = 0
    max_d4_bits = 0
    for weights, T in [([], 0), ([1], 1), ([2, 3, 5], 5), ([2, 4, 6], 5)]:
        m = len(weights) + 2
        ps = primes_above(3, m)
        prod_p = 1
        for p in ps:
            prod_p *= p
        for P in [1, 2, 10, 10**12]:
            h_par = (P + 1) * prod_p
            l = 2 * h_par + 1
            r = 2 * h_par + 3
            assert math.gcd(l, r) == 1
            data = construct_orient(weights, T, l=l, r=r, primes=ps)
            b, C = data["b"], data["C"]
            Co = C
            while Co % 2 == 0:
                Co //= 2
            L = C + (l + 2) * b
            A = (2 * L * L * b + 1) * l * r * Co
            B = l * A + 2
            c1, c2, c3 = l * A, B, r * A
            N = A * C + B * b
            max_d4_bits = max(max_d4_bits, bits(N))
            assert c1 < c2 < c3
            check_all_odd([c1, c2, c3, N])
            check_width_bound([c1, c2, c3], P)
            assert math.gcd(c1, c2) == 1
            assert math.gcd(c2, c3) == 1
            assert math.gcd(c1, c3) == A and A > 1
            assert math.gcd(c1, N) == 1 and math.gcd(c2, N) == 1 and math.gcd(c3, N) == 1
            assert L * L < A and b < A
            n = len(weights)
            for mask in range(1 << n):
                sol = [i for i in range(n) if (mask >> i) & 1]
                if sum(weights[i] for i in sol) == T:
                    Y = forward_oriented(data, sol)
                    a, x, y, d = oriented_to_quad(b, C, l, r, Y)
                    assert c1 * a * x + c2 * x * y + c3 * y * d == N
            d4_count += 1

    # Section 4.2: Pairwise-coprime d=5
    d5_count = 0
    max_d5_bits = 0
    for weights, T in [([], 0), ([1], 0), ([1], 1), ([2, 3, 5], 5), ([1, 1, 2, 3], 4)]:
        data = construct_orient(weights, T, l=1, r=3)
        b, C = data["b"], data["C"]
        L = C + b
        assert L % 2 == 1
        R = 4 * L + 1
        g = [1, R, 3, 0]
        K = C + R * b
        assert 3 * L < K < R * L
        for P in [1, 5, 10**8]:
            c, N = apply_lem_one(g, L, K, R, P)
            max_d5_bits = max(max_d5_bits, bits(N))
            assert len(set(c)) == 4
            n = len(weights)
            for mask in range(1 << n):
                sol = [i for i in range(n) if (mask >> i) & 1]
                if sum(weights[i] for i in sol) == T:
                    Y = forward_oriented(data, sol)
                    a, x, y, d = oriented_to_quad(b, C, 1, 3, Y)
                    e = 2 * y
                    prods = [a * x, x * y, y * d, d * e]
                    assert sum(prods) == L
                    assert sum(ci * pi for ci, pi in zip(c, prods)) == N
            d5_count += 1

    print(
        f"  PASS: {len(lem_one_cases)} lem:one brute-force checks, {d4_count} narrow d=4 "
        f"(max bits(N)={max_d4_bits}), {d5_count} coprime d=5 (max bits(N)={max_d5_bits})."
    )


# =====================================================================
# SECTION 6: lem:rows, §6.2 incomplete bipartite, §6.3 K_{s+1,t+1}
# =====================================================================

def apply_lem_rows(A_mat: list[list[int]], h_vec: list[int], L: int, P: int) -> tuple[list[int], int]:
    """Pack k integral equations A_mat * z = h_vec at odd total L into one row via lem:one."""
    k = len(A_mat)
    assert k == len(h_vec) and k >= 1
    s = len(A_mat[0])
    assert L > 0 and L % 2 == 1
    cols = [tuple(A_mat[r][c] for r in range(k)) for c in range(s)]
    assert len(set(cols)) == s, f"Duplicate columns in A: {cols}"
    h_tup = tuple(h_vec)
    for col in cols:
        assert h_tup != tuple(L * x for x in col), f"h == L * col for {col}"

    M = max([1] + [abs(x) for row in A_mat for x in row] + [abs(x) for x in h_vec])
    D = 4 * (L + 1) * M + 1
    packed_cols = [sum(col[j] * (D**j) for j in range(k)) for col in cols]
    packed_h = sum(h_vec[j] * (D**j) for j in range(k))
    assert len(set(packed_cols)) == s
    assert all(packed_h != L * g for g in packed_cols)

    # Shift by a common nonnegative integer so both packed columns and packed target are >= 0
    shift = max([0] + [-g for g in packed_cols] + [ceil_div(-packed_h, L)])
    g = [val + shift for val in packed_cols]
    K = packed_h + L * shift
    assert all(val >= 0 for val in g) and K >= 0
    R = max(g + [K])
    return apply_lem_one(g, L, K, R, P)


def is_connected_bipartite(p: int, q: int, edges: list[tuple[int, int]]) -> bool:
    if not edges:
        return False
    adj: list[list[int]] = [[] for _ in range(p + q)]
    for u, v in edges:
        adj[u].append(p + v)
        adj[p + v].append(u)
    seen = {0}
    stack = [0]
    while stack:
        cur = stack.pop()
        for nxt in adj[cur]:
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    return len(seen) == p + q


def find_induced_p4(p: int, q: int, edges: list[tuple[int, int]]) -> tuple[int, int, int, int]:
    """Find induced P4 = (a, x, y, d) with a, y in Side A (0..p-1) and x, d in Side B (p..p+q-1)."""
    edge_set = set()
    adj: list[set[int]] = [set() for _ in range(p + q)]
    for u, v in edges:
        edge_set.add((u, p + v))
        adj[u].add(p + v)
        adj[p + v].add(u)
    best_path = None
    for u in range(p):
        for v in range(q):
            w = p + v
            if (u, w) in edge_set:
                continue
            parent = {u: -1}
            queue = [u]
            idx = 0
            while idx < len(queue):
                cur = queue[idx]
                idx += 1
                if cur == w:
                    break
                for nxt in sorted(adj[cur]):
                    if nxt not in parent:
                        parent[nxt] = cur
                        queue.append(nxt)
            assert w in parent
            path = []
            cur = w
            while cur != -1:
                path.append(cur)
                cur = parent[cur]
            path.reverse()
            assert len(path) >= 4 and (len(path) - 1) % 2 == 1
            best_path = path
            break
        if best_path is not None:
            break
    assert best_path is not None
    a, x, y, d = best_path[0], best_path[1], best_path[2], best_path[3]
    assert a < p and y < p and x >= p and d >= p
    assert x in adj[a] and y in adj[x] and d in adj[y]
    assert d not in adj[a]
    return a, x, y, d


def build_incomplete_support_plan(p: int, q: int, edges: list[tuple[int, int]]) -> dict:
    """Section 6.2 role and multiplier assignment for an incomplete non-star bipartite graph."""
    assert p + q >= 5
    a, x, y, d = find_induced_p4(p, q, edges)
    v_edges = [(u, p + v) for u, v in edges]
    path_set = {a, x, y, d}
    path_edges = {(a, x), (y, x), (y, d)}

    role = {a: "a", x: "x", y: "y", d: "d"}
    for u in range(p):
        if u not in role:
            role[u] = "y"
    for w in range(p, p + q):
        if w not in role:
            role[w] = "x"

    def edge_type(u: int, w: int) -> str:
        ru, rw = role[u], role[w]
        if (ru, rw) == ("a", "x"):
            return "U"
        if (ru, rw) == ("y", "x"):
            return "F"
        if (ru, rw) == ("y", "d"):
            return "V"
        raise AssertionError(f"Forbidden edge type ({ru}, {rw}) on edge ({u}, {w})")

    extra_uv = [e for e in v_edges if e not in path_edges and edge_type(*e) in ("U", "V")]
    if not extra_uv:
        deg_a = sum(1 for u, _ in v_edges if u == a)
        deg_d = sum(1 for _, w in v_edges if w == d)
        assert deg_a == 1 and deg_d == 1
        extras_A = [u for u in range(p) if u not in path_set]
        extras_B = [w for w in range(p, p + q) if w not in path_set]
        if extras_A:
            role[extras_A[0]] = "a"
        else:
            assert extras_B
            role[extras_B[0]] = "d"
        extra_uv = [e for e in v_edges if e not in path_edges and edge_type(*e) in ("U", "V")]
        assert len(extra_uv) >= 1

    etypes = {e: edge_type(*e) for e in v_edges}
    mult = {v: (1 if v in path_set else 2) for v in range(p + q)}

    def totals() -> dict[str, int]:
        t = {"U": 0, "F": 0, "V": 0}
        for e in v_edges:
            t[etypes[e]] += mult[e[0]] * mult[e[1]]
        return t

    tot = totals()
    assert tot["U"] % 2 == 1 and tot["F"] % 2 == 1 and tot["V"] % 2 == 1
    if tot["U"] == tot["V"]:
        e0 = extra_uv[0]
        extra_v = e0[0] if e0[0] not in path_set else e0[1]
        assert extra_v not in path_set
        old_u, old_v = tot["U"], tot["V"]
        mult[extra_v] = 4
        tot = totals()
        assert (tot["U"] > old_u and tot["V"] == old_v) or (tot["V"] > old_v and tot["U"] == old_u)
        assert tot["U"] % 2 == 1 and tot["F"] % 2 == 1 and tot["V"] % 2 == 1

    u_tot, f_tot, v_tot = tot["U"], tot["F"], tot["V"]
    assert u_tot != v_tot
    if u_tot > v_tot:
        swap_role = {"a": "d", "d": "a", "x": "y", "y": "x"}
        role = {v: swap_role[r] for v, r in role.items()}
        swap_t = {"U": "V", "V": "U", "F": "F"}
        etypes = {e: swap_t[t] for e, t in etypes.items()}
        a, x, y, d = d, y, x, a
        u_tot, v_tot = v_tot, u_tot

    rep_edges = {}
    for e in v_edges:
        if e[0] in path_set and e[1] in path_set:
            rep_edges[etypes[e]] = e
    assert set(rep_edges.keys()) == {"U", "F", "V"}

    g_gcd = math.gcd(u_tot, v_tot)
    l = u_tot // g_gcd
    r = v_tot // g_gcd
    assert 1 <= l < r and l % 2 == 1 and r % 2 == 1 and math.gcd(l, r) == 1

    return {
        "p": p,
        "q": q,
        "v_edges": v_edges,
        "role": role,
        "etypes": etypes,
        "mult": mult,
        "rep_edges": rep_edges,
        "u": u_tot,
        "f": f_tot,
        "v": v_tot,
        "g": g_gcd,
        "l": l,
        "r": r,
    }


def verify_suite_5_graphs() -> None:
    print("[Suite 5] Section 6: thm:graph (lem:rows, exhaustive §6.2, complete §6.3)")
    # 5A: Brute-force test of lem:rows (U + 3V = 10, F = 3, Z = 2U, total L = 9)
    A_test = [
        [1, 0, 3, 0],
        [0, 1, 0, 0],
        [-2, 0, 0, 1],
    ]
    h_test = [10, 3, 0]
    c, N = apply_lem_rows(A_test, h_test, L=9, P=5)
    sols_row, sols_sys = [], []
    for z in itertools.product(range(11), repeat=4):
        if sum(ci * zi for ci, zi in zip(c, z)) == N:
            sols_row.append(z)
        if sum(z) == 9 and z[0] + 3 * z[2] == 10 and z[1] == 3 and z[3] == 2 * z[0]:
            sols_sys.append(z)
    assert sols_row == sols_sys and sols_row == [(1, 3, 3, 2)]

    # 5B: Exhaustive §6.2 check on all labelled connected non-star incomplete bipartite graphs (p+q <= 7)
    tested_incomplete = 0
    full_encoded_count = 0
    for p, q in [(2, 3), (2, 4), (2, 5), (3, 3), (3, 4)]:
        all_pairs = [(u, v) for u in range(p) for v in range(q)]
        num_e = len(all_pairs)
        for mask in range(1, (1 << num_e) - 1):
            edges = [all_pairs[i] for i in range(num_e) if (mask >> i) & 1]
            if not is_connected_bipartite(p, q, edges):
                continue
            tested_incomplete += 1
            plan = build_incomplete_support_plan(p, q, edges)
            v_edges = plan["v_edges"]
            rep_U, rep_F, rep_V = (
                plan["rep_edges"]["U"],
                plan["rep_edges"]["F"],
                plan["rep_edges"]["V"],
            )
            col_idx = {e: idx for idx, e in enumerate(v_edges)}
            s_cols = len(v_edges)
            row0 = [0] * s_cols
            row0[col_idx[rep_U]] = plan["l"]
            row0[col_idx[rep_V]] = plan["r"]
            row1 = [0] * s_cols
            row1[col_idx[rep_F]] = 1
            A_mat = [row0, row1]
            for e in v_edges:
                if e in (rep_U, rep_F, rep_V):
                    continue
                row = [0] * s_cols
                row[col_idx[e]] = 1
                rep_e = plan["rep_edges"][plan["etypes"][e]]
                row[col_idx[rep_e]] = -(plan["mult"][e[0]] * plan["mult"][e[1]])
                A_mat.append(row)
            k = len(A_mat)
            cols = [tuple(A_mat[rr][cc] for rr in range(k)) for cc in range(s_cols)]
            assert len(set(cols)) == s_cols
            if full_encoded_count < 20 or tested_incomplete % 200 == 0:
                weights, T = [1, 2], 2
                ps = primes_above(max(3, plan["u"], plan["v"]), len(weights) + 2)
                data = construct_orient(weights, T, l=plan["l"], r=plan["r"], primes=ps)
                b, C = data["b"], data["C"]
                L = plan["g"] * C + plan["f"] * b
                h_real = [C, b] + [0] * (k - 2)
                c_vec, N = apply_lem_rows(A_mat, h_real, L, P=3)
                Y = forward_oriented(data, [1])
                a_v, x_v, y_v, d_v = oriented_to_quad(b, C, plan["l"], plan["r"], Y)
                role_val = {"a": a_v, "x": x_v, "y": y_v, "d": d_v}
                vx = [plan["mult"][v] * role_val[plan["role"][v]] for v in range(p + q)]
                assert all(val > 0 for val in vx)
                edge_prods = [vx[u] * vx[w] for u, w in v_edges]
                assert sum(edge_prods) == L
                assert sum(ci * pi for ci, pi in zip(c_vec, edge_prods)) == N
                full_encoded_count += 1

    # 5C: Exhaustive §6.3 K_{s+1,t+1} check for 1 <= s, t <= 4
    complete_count = 0
    for s in range(1, 5):
        for t in range(1, 5):
            weights, T = [1, 2], 2
            data = construct_orient(weights, T, l=1, r=3, D_factor=(s + t + 1))
            b, C = data["b"], data["C"]
            assert b > max(s, t) * C
            v_edges = [(i, j) for i in range(s + 1) for j in range(t + 1)]
            rep_U, rep_V, rep_Z, rep_F = (0, 0), (s, 1), (0, 1), (s, 0)
            col_idx = {e: idx for idx, e in enumerate(v_edges)}
            m_e = len(v_edges)
            row0 = [0] * m_e
            row0[col_idx[rep_U]] = 1
            row0[col_idx[rep_V]] = 3
            row0[col_idx[rep_Z]] = t + 3 * s
            row1 = [0] * m_e
            row1[col_idx[rep_F]] = 1
            row1[col_idx[rep_U]] = s
            row1[col_idx[rep_V]] = t
            row1[col_idx[rep_Z]] = s * t
            A_mat = [row0, row1]
            h_vec = [C, b]
            for i in range(s + 1):
                for j in range(t + 1):
                    e = (i, j)
                    if e in (rep_U, rep_V, rep_Z, rep_F):
                        continue
                    row = [0] * m_e
                    row[col_idx[e]] = 1
                    if i < s and j == 0:
                        row[col_idx[rep_U]] = -1
                    elif i == s and j >= 1:
                        row[col_idx[rep_V]] = -1
                    elif i < s and j >= 1:
                        row[col_idx[rep_Z]] = -1
                    else:
                        raise AssertionError("Unexpected edge")
                    A_mat.append(row)
                    h_vec.append(0)
            c_vec, N = apply_lem_rows(A_mat, h_vec, L=b, P=4)
            Y_ori = forward_oriented(data, [1])
            a_v, x_v, y_v, d_v = oriented_to_quad(b, C, 1, 3, Y_ori)
            X_new = x_v - t * d_v
            Y_new = y_v - s * a_v
            assert X_new > 0 and Y_new > 0
            left_vals = [a_v] * s + [Y_new]
            right_vals = [X_new] + [d_v] * t
            edge_prods = [left_vals[i] * right_vals[j] for i, j in v_edges]
            assert sum(edge_prods) == b
            assert sum(ci * pi for ci, pi in zip(c_vec, edge_prods)) == N
            complete_count += 1

    # 5D: Brute-force check of K_{2,2} shear + lem:rows on synthetic small (b, C)
    k22_cases = [(35, 22), (35, 32), (55, 18), (55, 26), (77, 20)]
    for b, C in k22_cases:
        assert C < b and b % 2 == 1 and math.gcd(b, C) == 1 and math.gcd(b, 3) == 1
        A_mat = [[1, 3, 4, 0], [1, 1, 1, 1]]
        c_vec, N = apply_lem_rows(A_mat, [C, b], L=b, P=2)
        k22_sols = []
        for a_v in range(1, b):
            for X_v in range(1, b // a_v + 1):
                for d_v in range(1, b // a_v + 1):
                    if b % (X_v + d_v) != 0:
                        continue
                    Y_v = b // (X_v + d_v) - a_v
                    if Y_v < 1:
                        continue
                    prods = [a_v * X_v, Y_v * d_v, a_v * d_v, Y_v * X_v]
                    if sum(ci * pi for ci, pi in zip(c_vec, prods)) == N:
                        k22_sols.append((a_v, X_v, Y_v, d_v))
        ori = [Y for Y in range(1, C) if (Y * (C - Y)) % b == 0 and Y % 3 == 0]
        assert len(k22_sols) == len(ori)

    print(
        f"  PASS: lem:rows brute force, all {tested_incomplete} labelled connected non-star "
        f"incomplete bipartite graphs (p+q<=7, {full_encoded_count} full encodings), "
        f"{complete_count} complete K_{{s+1,t+1}} graphs, {len(k22_cases)} K_{{2,2}} brute-force checks."
    )


# =====================================================================
# SECTION 8: thm:primepath END-TO-END WITH REAL PRIMES
# =====================================================================

def verify_suite_6_primepath() -> None:
    print("[Suite 6] Section 8: thm:primepath end-to-end with real primes (fixed seed)")
    rng = random.Random(20261216)
    test_cases = [
        ([], 0, 1),
        ([1], 0, 2),
        ([1], 1, 5),
        ([1, 1], 1, 3),
        ([1, 2], 2, 4),
        ([2, 4], 3, 2),
        ([1, 2, 3], 3, 10),
    ]
    total_divisors_checked = 0
    max_N_bits = 0
    for weights, T, P in test_cases:
        n = len(weights)
        m = n + 2
        a = markers(weights, T)
        H = 3 + sum(abs(x) for x in a)
        b_ij = {}
        for i in range(1, m + 1):
            b_ij[(i, 0)] = (3**i) * H
            b_ij[(i, 1)] = (3**i) * H + a[i - 1]
        assert all(v > 0 for v in b_ij.values())
        assert len(set(b_ij.values())) == 2 * m
        D = max(b_ij.values())
        A = 1
        while A <= 10**4 * m * m * D * D:
            A <<= 1

        A8 = A**8
        A9 = A**9
        A10 = A**10
        primes = {}
        intervals = []
        for i in range(1, m + 1):
            for j in (0, 1):
                s_ij = 4 if (i == m and j == 1) else 1
                left = s_ij * (A10 + b_ij[(i, j)] * A9)
                right = left + A8
                intervals.append((left, right))
                p_found = None
                for _ in range(10000):
                    cand = rng.randrange(left, right)
                    if cand % 2 == 0:
                        continue
                    if is_prime_det(cand):
                        p_found = cand
                        break
                assert p_found is not None, f"Failed to find prime in interval ({i},{j})"
                primes[(i, j)] = p_found

        intervals.sort()
        for k in range(len(intervals) - 1):
            assert intervals[k][1] <= intervals[k + 1][0]

        B = 2
        C = 1
        for i in range(1, m + 1):
            B *= primes[(i, 0)]
            C *= primes[(i, 1)]
        assert B % 2 == 0 and C % 2 == 1 and math.gcd(B, C) == 1 and 2 * B < C

        pairs = [(i, j) for i in range(1, m + 1) for j in (0, 1)]
        for mask in range(1 << (2 * m)):
            prod_p = 1
            prod_s = 1
            b_I = 0
            h_cnt = 0
            for idx, key in enumerate(pairs):
                if (mask >> idx) & 1:
                    prod_p *= primes[key]
                    if key == (m, 1):
                        prod_s *= 4
                    b_I += b_ij[key]
                    h_cnt += 1
            denom = (A ** (10 * h_cnt)) * prod_s
            lhs = 4 * A * prod_p - 4 * denom * (A + b_I)
            assert 0 <= lhs < denom

        src_sols = [
            [i for i in range(n) if (mask >> i) & 1]
            for mask in range(1 << n)
            if sum(weights[i] for i in range(n) if (mask >> i) & 1) == T
        ]
        good_F = []
        for use2 in (0, 1):
            for mask in range(1 << (2 * m)):
                total_divisors_checked += 1
                F = 2 if use2 else 1
                for idx, key in enumerate(pairs):
                    if (mask >> idx) & 1:
                        F *= primes[key]
                if B < F and 2 * F < C:
                    good_F.append((use2, mask, F))
        assert len(good_F) == len(src_sols)

        c, N = apply_lem_one([0, 2, 1], C - B, C, 2, P)
        max_N_bits = max(max_N_bits, bits(N))
        assert c[0] < c[2] < c[1]
        assert c[0] + c[1] == 2 * c[2]
        for use2, _, F in good_F:
            assert use2 == 1
            U = F - B
            V = C - 2 * F
            assert U > 0 and V > 0 and (U * V) % F == 0
            x = math.gcd(F, U)
            y = math.gcd(F, V)
            assert x * y == F
            a_v, d_v = U // x, V // y
            assert c[0] * a_v * x + c[1] * x * y + c[2] * y * d_v == N
            rec = [i - 1 for i in range(1, n + 1) if F % primes[(i, 1)] == 0]
            assert F % primes[(n + 1, 1)] == 0
            assert F % primes[(m, 1)] != 0
            assert rec in src_sols

    print(
        f"  PASS: {len(test_cases)} real-prime instances ({total_divisors_checked} divisors "
        f"tested, AP & pairwise coprimality verified, max bits(N)={max_N_bits})."
    )


# =====================================================================
# SECTION 9: thm:pathdivisor (prefix counts, factoring, disjoint union)
# =====================================================================

def div_count_interval(n: int, l: int, h: int) -> int:
    return sum(1 for d in range(l, h + 1) if n % d == 0)


def prefix_row_count(n: int, T: int, P: int) -> int:
    if T == 0:
        return 0
    J = 1
    while (1 << J) <= 10 * (n + 1) ** 2:
        J += 1
    C = (1 << J) * n
    u = C // (T + 1)
    assert T * (u + 1) < C <= (T + 1) * (u + 1)
    c, N = apply_lem_one([0, u + 1, 1], C - 1, C, u + 1, P)
    cnt = 0
    for F in range(1, C // (u + 1) + 2):
        U = u * F - 1
        V = C - (u + 1) * F
        if U > 0 and V > 0:
            assert math.gcd(U, F) == 1
            if (U * V) % F == 0:
                x = 1
                y = F
                a_v = U
                d_v = V // F
                assert c[0] * a_v * x + c[1] * x * y + c[2] * y * d_v == N
                cnt += 1
    return cnt


def factoring_oracle(n: int, T: int, P: int) -> bool:
    assert n >= 3 and n % 2 == 1 and 2 <= T <= n
    C = n**4
    u = C // (T + 1)
    if u % 2 == 0:
        u -= 1
    assert u % 2 == 1 and u <= C // (T + 1) < u + 2
    assert T * (u + 2) < C <= (T + 1) * (u + 2)
    B = 1
    while B < u:
        B <<= 1
    assert u <= B < 2 * u and B > T
    L = C - B
    K = 2 * C
    assert 2 * L < K < (u + 2) * L and C > 2 * (u + 2)
    c, N = apply_lem_one([0, u + 2, 2], L, K, u + 2, P)
    found = False
    for j in range(1, T + 3):
        F = 2 * j
        U = u * j - B
        V = C - (u + 2) * j
        if U > 0 and V > 0:
            assert 2 <= j <= T
            if j % 2 == 0:
                assert (U * V) % F != 0
            else:
                assert math.gcd(U, F) == 1 and V % 2 == 0
                div_ok = (U * V) % F == 0
                assert div_ok == (C % j == 0)
                if div_ok:
                    x, y, a_v, d_v = 1, F, U, V // F
                    assert c[0] * a_v * x + c[1] * x * y + c[2] * y * d_v == N
                    found = True
    return found


def find_close_primes(n: int, P: int) -> tuple[int, int]:
    """Deterministic dyadic sieve from Section 9.2."""
    X = 3
    while True:
        surv = [
            cand
            for cand in range(X if X % 2 == 1 else X + 1, 2 * X + 1, 2)
            if is_prime_det(cand) and n % cand != 0
        ]
        for i in range(len(surv) - 1):
            p, q = surv[i], surv[i + 1]
            if 4 * P * q < (4 * P + 1) * p:
                return p, q
        X *= 2


def odd_part(x: int) -> int:
    x = abs(x)
    assert x > 0
    while x % 2 == 0:
        x //= 2
    return x


def build_disjoint_union_instance(
    m: int, n: int, L: int, H: int, p: int, q: int, f: int, P: int
) -> tuple[list[int], int, dict]:
    K = 10**6 * (P + 1) * (p * q + 1) ** 2 * (n + 1) ** 3
    b_exp = 1
    qb = q
    while qb <= K:
        qb *= q
        b_exp += 1
    C = qb * m
    a_exp = 1
    B = p
    while B <= K or B * p * H <= C * q * L:
        B *= p
        a_exp += 1
    assert C * q * L < B * p * H
    while C * q * L < B * p * H:
        B *= p
        C *= q
        qb *= q
        a_exp += 1
        b_exp += 1
    assert B > K and qb > K
    assert B * p * H <= C * q * L < B * q * H

    f_inv_q = pow(f, -1, q)
    f_inv_p = pow(f, -1, p)
    u_rem, mod4pq = crt_list([(B * f_inv_q) % q, 0, B % 4], [q, p, 4])
    assert mod4pq == 4 * p * q
    u_min = B // L + 1
    u = u_min + ((u_rem - u_min) % mod4pq)
    assert u * L > B and u * (L - 1) < B

    v_rem, _ = crt_list([(C * f_inv_p) % p, 0, C % 4], [p, q, 4])
    v_max = ceil_div(C, H) - 1
    v = v_max - ((v_max - v_rem) % mod4pq)
    assert v > 0 and v * H < C and v * (H + 1) > C

    Delta = C * u - B * v
    assert Delta > 0

    M_odd = odd_part(p * q * u * v * B * C * Delta)
    diff_CB = abs(C - B)
    assert diff_CB > 0
    M1 = M_odd
    while True:
        g = math.gcd(M1, diff_CB)
        if g == 1:
            break
        M1 //= g
    M2 = M_odd // M1
    assert math.gcd(M1, M2) == 1 and math.gcd(M1, diff_CB) == 1
    w_mod4 = 3 if (C - B) % 4 == 0 else 1
    assert (C * w_mod4 - B) % 4 == 2
    w_rem, mod4M = crt_list([1 % M1, 2 % M2, w_mod4], [M1, M2, 4])
    w_min = B + u + 2 * q + 3
    w = w_min + ((w_rem - w_min) % mod4M)
    assert w > B + u + 2 * q + 2
    assert w % 2 == 1 and (C * w - B) % 4 == 2
    assert math.gcd(w * (C * w - B), M_odd) == 1

    J = v * w - u - 2 * q
    assert J > 0
    S = 10**4 * (P + 1) * (B + C + u + v + w + p + q + 1)
    R = 4 * p * q * u * v * B * C * Delta * J * (S**20)
    A = R * v + 1
    E = R * (u + 2 * q) + w
    assert math.gcd(A, E) == 1
    assert (v * E - u * A) % 2 == 0 and (C * E - B * A) % 2 == 0
    c1 = q * A
    c2 = (v * E - u * A) // 2
    c3 = p * E
    N = (C * E - B * A) // 2

    check_all_odd([c1, c2, c3, N])
    check_pairwise_coprime([c1, c2, c3, N])
    check_width_bound([c1, c2, c3], P)
    assert c1 >= R and c2 >= R and c3 >= R
    assert N < R * (S**3)
    assert S**5 < E

    return [c1, c2, c3], N, {"B": B, "C": C, "u": u, "v": v, "p": p, "q": q}


def verify_suite_7_pathdivisor() -> None:
    print("[Suite 7] Section 9: thm:pathdivisor (prefix counts, factoring, disjoint union)")
    # 7A: Prefix counts for all n=1..25 and all subintervals 1 <= l <= h <= n
    prefix_checks = 0
    subinterval_checks = 0
    for n in range(1, 26):
        e = 0
        tmp = n
        while tmp % 2 == 0:
            tmp //= 2
            e += 1
        pref = [0] * (n + 1)
        for T in range(1, n + 1):
            P_val = 1 if T % 3 == 0 else (5 if T % 3 == 1 else 50)
            c1 = prefix_row_count(n, T, P_val)
            c2 = prefix_row_count(n, T >> (e + 1), P_val)
            pref[T] = c1 - c2
            assert pref[T] == div_count_interval(n, 1, T)
            prefix_checks += 1
        for l in range(1, n + 1):
            for h in range(l, n + 1):
                assert pref[h] - pref[l - 1] == div_count_interval(n, l, h)
                subinterval_checks += 1
    print(
        f"  7A PASS: {prefix_checks} prefix counts and {subinterval_checks} subinterval differences (n=1..25)."
    )

    # 7B: Factoring oracle for all odd 3 <= n <= 51 and full binary-search factorization
    fac_queries = 0
    for n in range(3, 52, 2):
        spf = next(d for d in range(2, n + 1) if n % d == 0)
        for T in range(2, n + 1):
            res = factoring_oracle(n, T, P=3)
            assert res == (spf <= T)
            fac_queries += 1
    factored_targets = list(range(2, 81)) + [143, 221, 323, 1001]
    for n in factored_targets:
        rem = n
        factors = []
        while rem % 2 == 0:
            factors.append(2)
            rem //= 2
        while rem > 1:
            lo, hi = 2, rem
            while lo < hi:
                mid = (lo + hi) // 2
                if factoring_oracle(rem, mid, P=2):
                    hi = mid
                else:
                    lo = mid + 1
            assert is_prime_det(lo) and rem % lo == 0
            factors.append(lo)
            rem //= lo
        prod = 1
        for f in factors:
            prod *= f
        assert prod == n
    print(
        f"  7B PASS: {fac_queries} factoring queries (odd n=3..51) and {len(factored_targets)} full factorizations (up to 1001)."
    )

    # 7C: Arbitrary-interval disjoint union (§9.2-9.3)
    du_cases = [
        (1, 1, 1, 1),
        (2, 1, 2, 1),
        (4, 2, 2, 1),
        (8, 3, 7, 1),
        (12, 1, 12, 1),
        (12, 2, 6, 2),
        (15, 3, 5, 1),
        (15, 4, 4, 2),
        (15, 5, 5, 2),
        (24, 3, 8, 1),
        (30, 5, 15, 1),
        (36, 4, 18, 2),
        (45, 1, 45, 1),
        (30, 2, 10, 5),
    ]
    total_instances = 0
    max_du_bits = 0
    for n, l, h, P in du_cases:
        p, q = find_close_primes(n, P)
        assert p < q and is_prime_det(p) and is_prime_det(q) and n % p != 0 and n % q != 0
        assert 4 * P * q < (4 * P + 1) * p
        e = 0
        m = n
        while m % 2 == 0:
            m //= 2
            e += 1
        units = [f for f in range(1, 2 * p * q) if math.gcd(f, 2 * p * q) == 1]
        found_divisors = []
        for i in range(e + 1):
            L = ceil_div(l, 1 << i)
            H = min(m, h // (1 << i))
            if L > H:
                continue
            for f in units:
                has_div = any(m % F == 0 for F in range(L, H + 1) if F % (2 * p * q) == f)
                if P >= 5 and not has_div and f > 12:
                    continue
                c, N, info = build_disjoint_union_instance(m, n, L, H, p, q, f, P)
                total_instances += 1
                max_du_bits = max(max_du_bits, bits(N))
                B, C, u, v = info["B"], info["C"], info["u"], info["v"]
                for F in range(1, max(H + 3, L + 3)):
                    rhs1 = u * F - B
                    rhs2 = C - v * F
                    if rhs1 > 0 and rhs2 > 0 and rhs1 % (2 * q) == 0 and rhs2 % (2 * p) == 0:
                        assert L <= F <= H and F % (2 * p * q) == f
                        U = rhs1 // (2 * q)
                        V = rhs2 // (2 * p)
                        assert c[0] * U + c[1] * F + c[2] * V == N
                        div_ok = (U * V) % F == 0
                        assert div_ok == (m % F == 0)
                        if div_ok:
                            x = math.gcd(U, F)
                            y = math.gcd(V, F)
                            assert x * y == F
                            a_v, d_v = U // x, V // y
                            assert c[0] * a_v * x + c[1] * x * y + c[2] * y * d_v == N
                            found_divisors.append((1 << i) * F)
                for F in range(L, H + 1):
                    if F % (2 * p * q) != f:
                        assert not ((u * F - B) % (2 * q) == 0 and (C - v * F) % (2 * p) == 0)
        if P < 5:
            expected_divs = [d for d in range(l, h + 1) if n % d == 0]
            assert sorted(found_divisors) == expected_divs
    print(
        f"  7C PASS: {total_instances} arbitrary-interval disjoint-union instances across "
        f"{len(du_cases)} cases (max bits(N)={max_du_bits})."
    )


def main() -> None:
    verify_suite_1_markers_and_base10()
    verify_suite_2_orient()
    verify_suite_3_four_and_rank1()
    verify_suite_4_close()
    verify_suite_5_graphs()
    verify_suite_6_primepath()
    verify_suite_7_pathdivisor()
    print("ALL 7 VERIFICATION SUITES PASSED WITH ZERO FAILURES.")


if __name__ == "__main__":
    main()
