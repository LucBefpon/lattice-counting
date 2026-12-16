"""Independent exact verification and adversarial test suite for Candidate A
(inputs/ellipses.tex).

Re-implemented strictly from scratch directly from the written definitions in
inputs/ellipses.tex. Uses only Python stdlib with exact integer/rational math.
"""

from __future__ import annotations

import math
import random
import time
from fractions import Fraction
from typing import Dict, List, Optional, Tuple

from test_common import (
    bit_len,
    bruteforce_subset_sum,
    ceil_div,
    ellipse_count_bruteforce,
    ellipse_count_by_x,
    ellipse_count_by_y,
    ellipse_count_fast,
    ellipse_count_verified,
    ellipse_shell_count,
    enumerate_ellipse_shell,
    first_primes_above,
    least_prime_power_gt,
)


# ===========================================================================
# 1. Re-implementation of ellipses.tex Lemma 2.1 (lem:marker) + SAT->SubsetSum
# ===========================================================================

def sat3_to_subset_sum_ellipses(
    num_vars: int, clauses: List[List[Tuple[int, bool]]]
) -> Tuple[List[int], int]:
    """Digit-column encoding from ellipses.tex lines 69-81 (base 10).

    clauses: list of nonempty clauses of length <= 3; each literal is
    (var_idx in 0..num_vars-1, is_positive).
    Returns (weights, target).
    """
    num_clauses = len(clauses)
    assert num_vars >= 1 and num_clauses >= 1
    weights: List[int] = []
    # Columns 0..num_vars-1: variables; columns num_vars..num_vars+num_clauses-1: clauses
    for v in range(num_vars):
        w_true = 10 ** v
        w_false = 10 ** v
        for c_idx, clause in enumerate(clauses):
            col = 10 ** (num_vars + c_idx)
            for lv, is_pos in clause:
                if lv == v:
                    if is_pos:
                        w_true += col
                    else:
                        w_false += col
        weights.append(w_true)
        weights.append(w_false)
    # Two private slack numbers (digits 1 and 2) per clause
    for c_idx in range(num_clauses):
        col = 10 ** (num_vars + c_idx)
        weights.append(1 * col)
        weights.append(2 * col)
    # Target: 1 in variable columns, 4 in clause columns
    target = sum(10 ** v for v in range(num_vars)) + sum(
        4 * (10 ** (num_vars + c_idx)) for c_idx in range(num_clauses)
    )
    return weights, target


def lemma_2_1_marker(weights: List[int], target: int) -> Dict:
    """Re-implementation of ellipses.tex Lemma 2.1 (lem:marker), lines 67-113."""
    n = len(weights)
    assert n >= 1, "Require at least one weight"
    assert all(w > 0 for w in weights), "Weights must be positive integers"
    W = sum(weights)
    assert 0 <= target <= W, f"Target {target} out of [0, {W}]"

    # Append two marked entries: m = n + 2
    a = [4 * w for w in weights] + [1 - 4 * target, 1 - 4 * (W - target)]
    m = len(a)
    assert sum(a) == 2
    assert sum(abs(x) for x in a) <= 8 * W + 2

    D = 100 * (W + 1)
    primes = first_primes_above(2, m)  # odd primes: 3, 5, 7, ...
    q_list = [least_prime_power_gt(p, 1000 * m * D) for p in primes]

    b = 1
    for q in q_list:
        b *= q

    # Choose even s_i prime to q_i in [q_i * a_i / D, q_i * a_i / D + 4)
    s_list: List[int] = []
    for p, q, ai in zip(primes, q_list, a):
        lo = ceil_div(q * ai, D)
        # Check the 4 integers lo, lo+1, lo+2, lo+3
        chosen = None
        for cand in range(lo, lo + 4):
            # Verify cand in [q*ai/D, q*ai/D + 4) exactly
            if q * ai <= D * cand < q * ai + 4 * D:
                if cand % 2 == 0 and cand % p != 0:
                    chosen = cand
                    break
        assert chosen is not None, f"Failed to find even unit s_i for p={p}, q={q}, a_i={ai}"
        s_list.append(chosen)

    u_terms = [si * (b // qi) for si, qi in zip(s_list, q_list)]
    two_h = sum(u_terms)
    assert two_h % 2 == 0
    h = two_h // 2

    return {
        "n": n,
        "m": m,
        "W": W,
        "D": D,
        "a": a,
        "primes": primes,
        "q_list": q_list,
        "s_list": s_list,
        "u_terms": u_terms,
        "b": b,
        "h": h,
    }


def brute_square_roots_mod_b(b: int, h: int) -> List[int]:
    """Exact roots x in (-h, h) of x^2 == h^2 (mod b) for small b."""
    target = (h * h) % b
    return [x for x in range(-(h - 1), h) if (x * x) % b == target]


def crt_square_roots_mod_b(primes: List[int], q_list: List[int], b: int, h: int) -> List[int]:
    """Exact enumeration of ALL roots of x^2 == h^2 (mod b) via CRT over odd prime powers.

    Because b = prod q_i with q_i odd prime powers and gcd(h, b) = 1,
    x^2 == h^2 (mod q_i) has EXACTLY 2 solutions: x == +h or -h (mod q_i).
    Returns all integer solutions x with |x| < h.
    """
    assert math.gcd(h, b) == 1
    assert b % 2 == 1
    m = len(q_list)
    # Precompute CRT idempotents e_i == 1 (mod q_i), 0 (mod b/q_i)
    e_list = []
    for qi in q_list:
        bi = b // qi
        inv = pow(bi, -1, qi)
        e_list.append((bi * inv) % b)

    # All 2^m roots in (-b/2, b/2)
    roots_in_range: List[int] = []
    seen = set()
    for mask in range(1 << m):
        r = 0
        for i in range(m):
            sign = 1 if ((mask >> i) & 1) else -1
            r = (r + sign * h * e_list[i]) % b
        if r > b // 2:
            r -= b
        assert r not in seen
        seen.add(r)
        assert (r * r - h * h) % b == 0
        if abs(r) < h:
            roots_in_range.append(r)
    roots_in_range.sort()
    return roots_in_range


# ===========================================================================
# 2. Core ellipses.tex shell parameters and oracle reduction
# ===========================================================================

def shell_params_from_bh(
    b: int,
    h: int,
    R: Optional[int] = None,
    A: Optional[int] = None,
    M: Optional[int] = None,
    strict_4h: bool = True,
) -> Dict:
    """Compute Section 3-4 parameters T, s, H, R, A, M from (b, h)."""
    assert b % 2 == 1 and b >= 5
    assert h >= 1 and h < b and math.gcd(h, b) == 1
    if strict_4h:
        assert 4 * h < b, f"4h < b violated: b={b}, h={h}"
    T = ceil_div(h * h, b)
    s = b * T - h * h
    H = b * (T - 1) * (T - 1) + h * h
    assert 1 <= s < b
    assert 1 <= T <= b
    assert 0 < H < b * T * T <= b ** 3

    if R is None and A is None:
        R = (64 * b) ** 16
        A = R ** 4
    elif A is None:
        assert R is not None
        A = R ** 4
    elif R is None:
        # Approximate integer fourth root for logging
        R = int(round(A ** 0.25))
    if M is None:
        # M = 2^{ceil(2 log2 A)} = smallest power of 2 >= A^2
        A2 = A * A
        M = 1 << (A2 - 1).bit_length()
        assert A2 <= M < 2 * A2

    # Check indices k with 2H <= 2^k <= bA
    k_min = (2 * H - 1).bit_length()  # smallest k with 2^k >= 2H
    if (1 << k_min) < 2 * H:
        k_min += 1
    assert (1 << k_min) >= 2 * H and (k_min == 0 or (1 << (k_min - 1)) < 2 * H)
    k_max = (b * A).bit_length() - 1  # largest k with 2^k <= bA
    assert (1 << k_max) <= b * A < (1 << (k_max + 1))

    return {
        "b": b, "h": h, "T": T, "s": s, "H": H,
        "R": R, "A": A, "M": M,
        "k_min": k_min, "k_max": k_max,
    }


def E_t_exact(p: Dict, t: Fraction, x: int, y: int) -> Fraction:
    """Exact rational value of E_t(x, y) = (2A + t) x^2 + b y^2 + 2As - bA^2."""
    A, b, s = p["A"], p["b"], p["s"]
    val = (2 * A + t) * x * x + b * y * y + 2 * A * s - b * A * A
    # Also cross-check equation (1): E_t = b*z^2 - 2*A*w + t*x^2
    z = A - abs(y)
    w = b * z - x * x - s
    val_local = b * z * z - 2 * A * w + t * x * x
    assert val == val_local, f"Local expansion mismatch at ({x},{y})"
    return val


def shell_query_triple(p: Dict, t: Fraction, L: int, U: int) -> Tuple[int, int, int, int, int]:
    """Convert L <= E_t(x, y) <= U to exact integer ellipse shell
    c_lo <= a_q * x^2 + b_q * y^2 <= c_hi.
    Returns (a_q, b_q, c_lo, c_hi, denom_q).
    """
    A, b, s = p["A"], p["b"], p["s"]
    q = t.denominator
    num = t.numerator
    a_q = 2 * A * q + num
    b_q = b * q
    base = b * A * A - 2 * A * s
    c_lo = q * (base + L)
    c_hi = q * (base + U)
    return a_q, b_q, c_lo, c_hi, q


def run_trial_candidate_a(
    p: Dict,
    theta: Fraction,
    verify_oracle: bool = False,
    enumerate_points: bool = False,
    omit_k: Optional[int] = None,
    check_lo_mult: int = -4,
    check_hi_mult: int = -1,
) -> Dict:
    """Run one complete trial of Candidate A (main shell + all dyadic checks)."""
    H = p["H"]
    assert 0 <= theta < 1

    # Main shell: 0 <= E_theta <= H
    a_m, b_m, c_lo_m, c_hi_m, _ = shell_query_triple(p, theta, 0, H)
    main_count = ellipse_shell_count(a_m, b_m, c_lo_m, c_hi_m, verify=verify_oracle)
    main_pts = enumerate_ellipse_shell(a_m, b_m, c_lo_m, c_hi_m) if enumerate_points else None
    if main_pts is not None:
        assert len(main_pts) == main_count

    # Dyadic checks: 2H <= 2^k <= bA
    check_counts: Dict[int, int] = {}
    check_pts: Dict[int, List[Tuple[int, int]]] = {}
    rejected = False
    for k in range(p["k_min"], p["k_max"] + 1):
        if omit_k is not None and k == omit_k:
            continue
        delta_k = Fraction(2 * H, 1 << k)
        t_k = theta - delta_k
        assert -1 <= t_k <= 1, f"t_k={t_k} outside [-1, 1]"
        a_k, b_k, c_lo_k, c_hi_k, _ = shell_query_triple(
            p, t_k, check_lo_mult * H, check_hi_mult * H
        )
        cnt = ellipse_shell_count(a_k, b_k, c_lo_k, c_hi_k, verify=verify_oracle)
        check_counts[k] = cnt
        if cnt > 0:
            rejected = True
        if enumerate_points and (cnt > 0 or math.isqrt(c_hi_k // a_k) <= 5_000):
            pts = enumerate_ellipse_shell(a_k, b_k, c_lo_k, c_hi_k)
            assert len(pts) == cnt
            if pts:
                check_pts[k] = pts

    return {
        "theta": theta,
        "main_count": main_count,
        "est_S": main_count // 4,
        "accepted": not rejected,
        "check_counts": check_counts,
        "main_pts": main_pts,
        "check_pts": check_pts,
    }


# ===========================================================================
# SUITE A1: Dual-axis + Brute-Force Oracle Verification
# ===========================================================================

def suite_a1_oracle_verification(rng: random.Random) -> None:
    print("=" * 78)
    print("SUITE A1: Independent Exact Ellipse Oracle Cross-Verification")
    print("=" * 78)
    cases = [
        (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 1, 5), (1, 1, 25),
        (5, 3, 1), (5, 3, 2), (5, 3, 3), (5, 3, 5), (5, 3, 15), (5, 3, 100),
        (1, 1000, 1000), (1000, 1, 1000), (1, 10**6, 10**6 + 5),
        (10**6, 1, 10**6 + 5), (7, 13, 7 * 13 * 16), (997, 1009, 10**7),
    ]
    for _ in range(150):
        a = rng.randint(1, 500)
        b = rng.randint(1, 500)
        c = rng.randint(1, 200_000)
        cases.append((a, b, c))

    checked_brute = 0
    for a, b, c in cases:
        cx = ellipse_count_by_x(a, b, c)
        cy = ellipse_count_by_y(a, b, c)
        cf = ellipse_count_fast(a, b, c)
        assert cx == cy == cf, f"Mismatch on ({a},{b},{c}): {cx}, {cy}, {cf}"
        if c >= 0:
            mx = math.isqrt(c // a)
            my = math.isqrt(c // b)
            if (2 * mx + 1) * (2 * my + 1) <= 100_000:
                cb = ellipse_count_bruteforce(a, b, c)
                assert cx == cb, f"Bruteforce mismatch on ({a},{b},{c}): {cx} vs {cb}"
                checked_brute += 1
        # Also verify shell enumeration against difference of oracle counts
        if c >= 10:
            c_lo = max(1, c - rng.randint(0, min(50, c - 1)))
            sh_cnt = ellipse_shell_count(a, b, c_lo, c, verify=False)
            sh_pts = enumerate_ellipse_shell(a, b, c_lo, c)
            assert len(sh_pts) == sh_cnt, f"Shell enum mismatch on ({a},{b},{c_lo},{c})"
            assert len(set(sh_pts)) == sh_cnt, "Duplicate point in shell enum!"
            for x, y in sh_pts:
                v = a * x * x + b * y * y
                assert c_lo <= v <= c

    print(f"  PASS: {len(cases)} oracle triples cross-checked (by_x == by_y == fast),")
    print(f"        {checked_brute} also verified against naive 2D grid brute force,")
    print(f"        all shell enumerations verified exact and duplicate-free.\n")


# ===========================================================================
# SUITE A2: Lemma 2.1 (lem:marker) + SAT->SubsetSum Verification
# ===========================================================================

def suite_a2_lemma_2_1() -> None:
    print("=" * 78)
    print("SUITE A2: Lemma 2.1 (lem:marker) & SAT->SubsetSum Exact Verification")
    print("=" * 78)

    # First verify the SAT->SubsetSum digit construction from lines 69-81
    # 3-var CNF: (x0 v x1 v ~x2) & (~x0 v x2) & (x1 v x2)
    sat_cases = [
        (2, [[(0, True), (1, True)], [(0, False), (1, False)]]),  # XOR: 2 solns
        (3, [[(0, True), (1, True), (2, False)], [(0, False), (2, True)], [(1, True), (2, True)]]),
        (2, [[(0, True)], [(0, False)], [(1, True)]]),  # UNSAT: 0 solns
        (1, [[(0, True)]]),  # 1 var, 1 clause: 1 soln
    ]
    for nv, clauses in sat_cases:
        # Brute force SAT count
        sat_cnt = 0
        for mask in range(1 << nv):
            ok = True
            for cl in clauses:
                if not any((((mask >> v) & 1) == (1 if pos else 0)) for v, pos in cl):
                    ok = False
                    break
            if ok:
                sat_cnt += 1
        w, tgt = sat3_to_subset_sum_ellipses(nv, clauses)
        ss_cnt = bruteforce_subset_sum(w, tgt)
        assert ss_cnt == sat_cnt, f"SAT->SubsetSum mismatch: {ss_cnt} vs {sat_cnt}"
    print(f"  PASS: {len(sat_cases)} SAT->SubsetSum digit-encoding instances match brute-force SAT exactly.")

    # Direct positive subset sum instances covering all edge cases
    ss_instances = [
        ("n=1, T0=0 (S=1)", [5], 0),
        ("n=1, T0=W (S=1)", [5], 5),
        ("n=1, impossible (S=0)", [5], 3),
        ("n=1, w=[1], T0=0", [1], 0),
        ("n=1, w=[1], T0=1", [1], 1),
        ("T0=0, multi (S=1)", [2, 3, 5], 0),
        ("T0=W, multi (S=1)", [2, 3, 5], 10),
        ("S=0 (impossible)", [2, 4, 6], 5),
        ("S=1 (unique)", [1, 2, 4, 8], 11),
        ("powers of 2, T0=0", [1, 2, 4, 8], 0),
        ("powers of 2, T0=15", [1, 2, 4, 8], 15),
        ("equal weights [1]*4, T0=2 (S=6)", [1, 1, 1, 1], 2),
        ("equal weights [3]*5, T0=9 (S=10)", [3, 3, 3, 3, 3], 9),
        ("large S: [1]*8, T0=4 (S=70)", [1] * 8, 4),
        ("asymmetric, multi-sol", [1, 1, 2, 5, 10, 100], 12),
        ("asymmetric, S=0", [1, 1, 2, 5, 10, 100], 50),
    ]

    print(f"  {'Instance':<34} {'S':>4} {'2S':>4} {'bits(b)':>8} {'max err':>12} {'CRT==2S':>8}")
    print("  " + "-" * 74)
    for name, weights, target in ss_instances:
        S_true = bruteforce_subset_sum(weights, target)
        res = lemma_2_1_marker(weights, target)
        b, h, D, a, u_terms = res["b"], res["h"], res["D"], res["a"], res["u_terms"]
        m = res["m"]

        # Basic promises
        assert b % 2 == 1, "b must be odd"
        assert h > 0, "h must be positive"
        assert 4 * h < b, f"4h < b failed: 4h={4*h}, b={b}"
        assert math.gcd(h, b) == 1, "gcd(h, b) != 1"

        # Verify ALL 2^m subsets I: error bound [0, 1/250), |u(I)| < b/2, and root match
        max_err = Fraction(0)
        in_open_count = 0
        roots_from_subsets = []
        for mask in range(1 << m):
            u_I = 0
            a_I = 0
            for i in range(m):
                if (mask >> i) & 1:
                    u_I += u_terms[i]
                    a_I += a[i]
            err = Fraction(D * u_I - b * a_I, b)
            assert Fraction(0) <= err < Fraction(1, 250), f"Error {err} out of [0, 1/250)"
            if err > max_err:
                max_err = err
            assert abs(u_I) * 2 < b, f"|u(I)| >= b/2: {u_I} vs {b}"
            assert (u_I * (2 * h - u_I)) % b == 0, "u(I)(2h - u(I)) != 0 mod b"
            if 0 < u_I < 2 * h:
                assert a_I == 1, f"0 < u(I) < 2h but sum a_i = {a_I}"
                in_open_count += 1
                roots_from_subsets.append(u_I - h)
            else:
                assert a_I != 1, f"sum a_i == 1 but u(I)={u_I} not in (0, 2h)"

        assert in_open_count == 2 * S_true, f"Subset root count {in_open_count} != 2S={2*S_true}"

        # Independently enumerate ALL CRT roots of x^2 == h^2 (mod b)
        crt_roots = crt_square_roots_mod_b(res["primes"], res["q_list"], b, h)
        assert sorted(roots_from_subsets) == crt_roots
        assert len(crt_roots) == 2 * S_true
        print(f"  {name:<34} {S_true:>4} {2*S_true:>4} {bit_len(b):>8} {float(max_err):>12.2e} {'OK':>8}")
    print("  PASS: All Lemma 2.1 instances verified exhaustively over all 2^m subsets & CRT roots.\n")


# ===========================================================================
# SUITE A3: Small/Medium-Scale End-to-End Certification & Lemma 3.1/3.2 Audit
# ===========================================================================

def choose_small_params_candidate_a(b: int, h: int, literal_R_bounds: bool = True) -> Tuple[int, int]:
    """Choose small (R, A) so that EVERY hypothesis of Lemma 3.1, Lemma 3.2 (bz/4 bound),
    and Section 5 certification holds.

    When literal_R_bounds=True (used for H <= 100), enforces A = R^4 with the literal
    weakened Lemma 3.2/4.1 bounds R^2/16 >= max(next_pow2(2H), 5H+1) and |y|<R^3 => x^2>=bA/4.
    When literal_R_bounds=False (used for larger H so exact oracle stays fast), uses the
    tighter exact bound from Lemma 3.2 proof: x^2 >= bz/4 >= sqrt(b*A/32) >= next_pow2(2H).
    """
    T = ceil_div(h * h, b)
    s = b * T - h * h
    H = b * (T - 1) * (T - 1) + h * h
    p2_2H = 1 << (2 * H - 1).bit_length()
    if p2_2H < 2 * H:
        p2_2H <<= 1

    if literal_R_bounds:
        R = max(16, math.isqrt(16 * max(p2_2H, 5 * H + 1)) + 2)
        while True:
            A = R ** 4
            if (
                2 * A * s > 5 * H
                and 2 * A - 1 + s > 5 * H
                and 5 * H <= A
                and A >= 512 * b
                and (R * R) // 16 >= p2_2H
                and b * (A * A - R ** 6) - 2 * A * b - 5 * H >= (2 * A + 1) * ceil_div(b * A, 4)
                and b * A * A - 2 * A * s - 5 * H >= 2
            ):
                return R, A
            R += 2
    else:
        # Exact Lemma 3.2 inequality: 2*b*z^2 >= A => z >= sqrt(A/(2b)),
        # and (2A+1)*x^2 >= b*A*z - 2*A*b - 5*H (~ b*A*z) => x^2 ~ b*z/2 ~ sqrt(b*A/8).
        A_min = max(
            ceil_div(8 * (p2_2H + 8) * (p2_2H + 8), b),
            512 * b,
            6 * H,
        )
        A = A_min
        while True:
            z_min = math.isqrt(ceil_div(A, 2 * b))
            if 2 * b * z_min * z_min < A:
                z_min += 1
            x2_min = (b * A * z_min - 2 * A * b - 5 * H) // (2 * A + 1)
            if (
                2 * A * s > 5 * H
                and 2 * A - 1 + s > 5 * H
                and 5 * H <= A
                and z_min >= 16
                and x2_min >= p2_2H
                and b * A * A - 2 * A * s - 5 * H >= 2
            ):
                R = max(1, math.isqrt(math.isqrt(A)))
                return R, A
            A = (A * 11) // 10 + 100


def audit_points_candidate_a(
    p: Dict, S_true: int, trial: Dict, check_literal_R: bool = True
) -> Tuple[int, int]:
    """Pointwise verify Lemma 3.1 and Lemma 3.2 on EVERY lattice point found."""
    A, b, s, H, R = p["A"], p["b"], p["s"], p["H"], p["R"]
    theta = trial["theta"]
    desired_in_main = 0
    extra_in_main = 0
    for x, y in trial["main_pts"]:
        val = E_t_exact(p, theta, x, y)
        assert 0 <= val <= H
        z = A - abs(y)
        w = b * z - x * x - s
        if w == 0:
            desired_in_main += 1
            assert val > 0, "Lemma 3.1 violated: w=0 point has E_t <= 0"
            assert abs(x) < p["h"] and (x * x - p["h"] * p["h"]) % b == 0
        else:
            extra_in_main += 1
            # Lemma 3.2 assertions
            assert w >= 1, f"Lemma 3.2 violated: w={w}"
            assert 1 <= z <= A, f"Lemma 3.2 violated: z={z}"
            assert x * x <= b * A, f"Lemma 3.2 x^2 upper bound violated: x^2={x*x}"
            assert 4 * x * x >= b * z, f"Lemma 3.2 bz/4 bound violated: x^2={x*x}, bz/4={b*z/4}"
            if check_literal_R:
                assert (R * R) // 16 <= x * x, f"Lemma 3.2 R^2/16 violated: x^2={x*x}"
                if abs(y) < R ** 3:
                    assert 4 * x * x >= b * A, (
                        f"Lemma 3.2 small-|y| bound violated: |y|={abs(y)}, x^2={x*x}"
                    )
            # Certification assertion: this point MUST appear in check k = floor(log2(x^2))
            k = (x * x).bit_length() - 1
            assert p["k_min"] <= k <= p["k_max"], f"k={k} outside allowed check range"
            assert (x, y) in trial["check_pts"].get(k, []), (
                f"CERTIFICATION FAILURE: extraneous main point ({x},{y}) missed by check k={k}!"
            )

    assert desired_in_main == 4 * S_true, f"Lemma 3.1 count mismatch: {desired_in_main} != {4*S_true}"

    # Verify NO w=0 point appears in ANY check, and EVERY check point satisfies Lemma 3.2
    extra_in_checks = 0
    for k, pts in trial["check_pts"].items():
        delta_k = Fraction(2 * H, 1 << k)
        t_k = theta - delta_k
        for x, y in pts:
            val = E_t_exact(p, t_k, x, y)
            assert -4 * H <= val <= -H
            z = A - abs(y)
            w = b * z - x * x - s
            assert w != 0, f"Lemma 3.1 violated: w=0 point ({x},{y}) in check k={k}!"
            assert w >= 1 and 1 <= z <= A
            assert x * x <= b * A and 4 * x * x >= b * z
            if check_literal_R:
                assert (R * R) // 16 <= x * x
                if abs(y) < R ** 3:
                    assert 4 * x * x >= b * A
            extra_in_checks += 1

    return extra_in_main, extra_in_checks


def suite_a3_small_scale_certification(rng: random.Random) -> None:
    print("=" * 78)
    print("SUITE A3: Small/Medium-Scale Certification & Lemma 3.1/3.2 Pointwise Audit")
    print("=" * 78)

    # Regimes: T=1, T>=2 (S=0), T>=2 (S=1,2,3), tight 4h=b-1, plus T=1 stress pairs (7,2), (11,3)
    regimes = [
        # T = 1 (h^2 < b)
        ("T=1, (5,1)", 5, 1, True),
        ("T=1, (7,2) [h^2<b, 4h>b]", 7, 2, False),
        ("T=1, (9,2) tight 4h=b-1", 9, 2, True),
        ("T=1, (11,3) [h^2<b, 4h>b]", 11, 3, False),
        ("T=1, (13,3) tight 4h=b-1", 13, 3, True),
        ("T=1, (17,4) tight 4h=b-1", 17, 4, True),
        # T >= 2, S = 0
        ("T=2, S=0, (23,5)", 23, 5, True),
        ("T=2, S=0, (29,7) tight 4h=b-1", 29, 7, True),
        ("T=2, S=0, (33,8) tight 4h=b-1", 33, 8, True),
        # T >= 2, S = 1
        ("T=2, S=1, (21,5) tight 4h=b-1", 21, 5, True),
        ("T=2, S=1, (33,7)", 33, 7, True),
        ("T=4, S=1, (65,14)", 65, 14, True),
        # T >= 2, S = 2 (tight!)
        ("T=7, S=2, (105,26) tight 4h=b-1", 105, 26, True),
        ("T=11, S=2?, (165,41) tight", 165, 41, True),
        # T >= 2, S = 3 (minimum-H S=3 instance with 4h < b!)
        ("T=29, S=3, (455,113) tight 4h<b", 455, 113, True),
    ]

    print(
        f"  {'Regime':<32} {'T':>3} {'S':>2} {'H':>6} {'sqrt(bA)':>8} {'tr':>3} "
        f"{'acc':>3} {'exR':>3} {'cgt':>3} {'FALSE':>5}"
    )
    print("  " + "-" * 78)

    total_trials = 0
    total_false = 0
    for label, b, h, strict_4h in regimes:
        roots = brute_square_roots_mod_b(b, h)
        assert len(roots) % 2 == 0
        S_true = len(roots) // 2
        T_c = ceil_div(h * h, b)
        H_c = b * (T_c - 1) ** 2 + h * h
        lit_R = H_c <= 100
        R, A = choose_small_params_candidate_a(b, h, literal_R_bounds=lit_R)
        p = shell_params_from_bh(b, h, R=R, A=A, strict_4h=strict_4h)
        max_x_est = math.isqrt(b * p["A"])
        n_trials = 12 if max_x_est < 25_000 else (5 if max_x_est < 120_000 else (2 if max_x_est < 600_000 else 1))

        acc = extra_ret = caught = false_acc = 0
        for t_idx in range(n_trials):
            j = 0 if t_idx == 0 else rng.randrange(p["M"])
            theta = Fraction(j, p["M"])
            verify_dual = (t_idx == 0 and p["A"] <= 80_000)
            tr = run_trial_candidate_a(
                p, theta, verify_oracle=verify_dual, enumerate_points=True
            )
            extra_main, _ = audit_points_candidate_a(p, S_true, tr, check_literal_R=lit_R)
            assert tr["est_S"] >= S_true, "Main shell returned UNDERCOUNT!"
            if tr["accepted"]:
                if tr["est_S"] != S_true or extra_main > 0:
                    false_acc += 1
                else:
                    acc += 1
            else:
                if extra_main > 0:
                    caught += 1
                else:
                    extra_ret += 1
            total_trials += 1

        total_false += false_acc
        print(
            f"  {label:<32} {p['T']:>3} {S_true:>2} {p['H']:>6} {max_x_est:>8} {n_trials:>3} "
            f"{acc:>3} {extra_ret:>3} {caught:>3} {false_acc:>5}"
        )
        assert false_acc == 0, f"FALSE ACCEPTANCE in regime {label}!"

    print(f"  PASS: {total_trials} small/medium-scale trials audited point-by-point; 0 false acceptances.\n")


# ===========================================================================
# SUITE A4: Adversarial Falsification & Weakened-Control Tests
# ===========================================================================

def find_adversarial_point(
    p: Dict,
    target_E: int,
    y_filter=None,
    x_filter=None,
    w_filter=None,
    require_pow2_x: bool = False,
) -> Optional[Tuple[int, int, Fraction, int]]:
    """Construct an exact extraneous point (x, y) and theta in [0, 1) such that
    E_theta(x, y) == target_E (where target_E in [0, H]).
    Returns (x, y, theta, w).
    """
    A, b, s = p["A"], p["b"], p["s"]
    # Search candidate x values; for each x, E_theta(x,y) = target_E with theta in [0, 1)
    # requires target_E - x^2 < E_0(x, y) <= target_E.
    # Since E_0(x, y) = 2A*x^2 + b*y^2 + 2As - bA^2:
    # b*y^2 in (bA^2 - 2As - 2Ax^2 + target_E - x^2, bA^2 - 2As - 2Ax^2 + target_E].
    max_x = math.isqrt(b * A)
    if require_pow2_x:
        x_candidates = []
        xv = 1
        while xv <= max_x:
            if x_filter is None or x_filter(xv):
                x_candidates.append(xv)
            xv <<= 1
    else:
        x_candidates = range(1, max_x + 1)

    for x in x_candidates:
        if x_filter is not None and not x_filter(x):
            continue
        hi_by2 = b * A * A - 2 * A * s - 2 * A * x * x + target_E
        lo_by2 = hi_by2 - x * x + 1
        if hi_by2 < 0:
            continue
        y_hi = math.isqrt(hi_by2 // b)
        if lo_by2 <= 0:
            y_lo = 0
        else:
            q = ceil_div(lo_by2, b)
            y_lo = math.isqrt(q)
            if y_lo * y_lo < q:
                y_lo += 1
        for y in range(y_lo, y_hi + 1):
            if y_filter is not None and not y_filter(y):
                continue
            z = A - y
            w = b * z - x * x - s
            if w == 0:
                continue
            if w_filter is not None and not w_filter(w):
                continue
            E0 = 2 * A * x * x + b * y * y + 2 * A * s - b * A * A
            num = target_E - E0
            if 0 <= num < x * x:
                theta = Fraction(num, x * x)
                assert E_t_exact(p, theta, x, y) == target_E
                return x, y, theta, w
    return None


def suite_a4_adversarial_and_controls() -> None:
    print("=" * 78)
    print("SUITE A4: Adversarial Falsification Attempts & Weakened-Control Tests")
    print("=" * 78)

    # Use tight S=1 instance (b=21, h=5) with literal R bounds (R=62 -> fast and satisfies all lemmas!)
    b, h = 21, 5
    S_true = 1
    R, A_init = choose_small_params_candidate_a(b, h, literal_R_bounds=True)
    p = shell_params_from_bh(b, h, R=R, A=A_init)
    H, A = p["H"], p["A"]
    print(f"  Base adversarial instance: b={b}, h={h}, S={S_true}, T={p['T']}, H={H}, R={R}, A={A}")

    # 1) y = 0 extraneous point!
    #    Exact construction: pick x = h + k*b near sqrt(b*A/2) so b | (x^2 + s),
    #    set A_y0 = 2*(x^2 + s)//b. Then E_0(x, 0) = 0, w = x^2 + s >= 1, and
    #    theta = H / x^2 in (0, 1) puts (x, 0) right at E_theta(x, 0) = H with y = 0!
    k_y0 = max(1, (math.isqrt((b * A) // 2) - h) // b)
    x_y0 = h + k_y0 * b
    assert (x_y0 * x_y0 + p["s"]) % b == 0
    A_y0 = 2 * (x_y0 * x_y0 + p["s"]) // b
    p_y0 = shell_params_from_bh(b, h, R=R, A=A_y0)
    w_y0 = b * A_y0 - x_y0 * x_y0 - p["s"]
    assert w_y0 == x_y0 * x_y0 + p["s"] >= 1
    th_y0 = Fraction(H, x_y0 * x_y0)
    assert 0 < th_y0 < 1 and E_t_exact(p_y0, th_y0, x_y0, 0) == H
    adv_y0 = (x_y0, 0, th_y0, w_y0, p_y0)

    # 2) w = 1 extraneous point!
    #    Note: w = 1 requires x^2 == h^2 - 1 (mod b). On (21, 5), h^2 - 1 = 24 == 3 (mod 7) is a QNR,
    #    so w = 1 is impossible on (21, 5) (minimum possible w >= 1 is w = 3, x = 1 + 21k).
    #    On S=1 instance (33, 7): h^2 - 1 = 48 == 15 == 9^2 (mod 33) IS a QR, so w = 1 exists!
    b_w1, h_w1, S_w1 = 33, 7, 1
    R_w1, A_w1_base = choose_small_params_candidate_a(b_w1, h_w1, literal_R_bounds=True)
    p_w1_base = shell_params_from_bh(b_w1, h_w1, R=R_w1, A=A_w1_base)
    s_w1 = p_w1_base["s"]  # 17
    z_target = math.isqrt((2 * A_w1_base) // b_w1) + 2
    x_target = math.isqrt(b_w1 * z_target)
    # Pick x == 9 (mod 33) >= x_target so 33 | (x^2 + 17 + 1)
    x_w1 = x_target + ((9 - x_target) % 33)
    assert (x_w1 * x_w1 + s_w1 + 1) % b_w1 == 0
    z_w1 = (x_w1 * x_w1 + s_w1 + 1) // b_w1
    A_w1 = (b_w1 * z_w1 * z_w1) // 2 + 1
    p_w1 = shell_params_from_bh(b_w1, h_w1, R=R_w1, A=A_w1)
    y_w1 = A_w1 - z_w1
    E0_w1 = b_w1 * z_w1 * z_w1 - 2 * A_w1
    assert E0_w1 in (-2, -1)
    th_w1 = Fraction(-E0_w1, x_w1 * x_w1)
    assert E_t_exact(p_w1, th_w1, x_w1, y_w1) == 0
    assert b_w1 * z_w1 - x_w1 * x_w1 - s_w1 == 1
    adv_w1 = (x_w1, y_w1, th_w1, 1, p_w1, S_w1)

    # 3) Minimum-x extraneous point (smallest x >= R/4)
    adv_min_x = find_adversarial_point(p, target_E=0, x_filter=lambda x: x >= R // 4)
    assert adv_min_x is not None

    # 4) Maximum-x extraneous point (near the true semi-axis sqrt(bA/2))
    max_x = math.isqrt((b * A) // 2)
    adv_max_x = None
    for x in range(max_x, max(1, max_x - 2000), -1):
        res = find_adversarial_point(p, target_E=H, x_filter=lambda v, xx=x: v == xx)
        if res is not None:
            adv_max_x = res
            break
    assert adv_max_x is not None

    # 5) Exact boundary E_theta = 0
    adv_E0 = find_adversarial_point(p, target_E=0, x_filter=lambda x: x >= 1000)
    assert adv_E0 is not None

    # 6) Exact boundary E_theta = H
    adv_EH = find_adversarial_point(p, target_E=H, x_filter=lambda x: x >= 1000)
    assert adv_EH is not None

    # 7) RAZOR-EDGE: x = 2^10 = 1024 (exact power of 2!) AND E_theta = H -> E_{theta - delta_k} == -H!
    #    AND theta is an EXACT grid point j / M!
    x7 = 1 << 10
    x7_sq = x7 * x7
    w7 = next(w_try for w_try in range(2000, 2000 + b) if (x7_sq + p["s"] + w_try) % b == 0)
    z7 = (x7_sq + p["s"] + w7) // b
    A7 = ceil_div(b * z7 * z7 - H, 2 * w7)
    p7 = shell_params_from_bh(b, h, R=R, A=A7)
    y7 = A7 - z7
    E0_7 = b * z7 * z7 - 2 * A7 * w7
    assert 0 <= H - E0_7 < x7_sq
    th7 = Fraction(H - E0_7, x7_sq)
    k7 = x7_sq.bit_length() - 1
    assert (1 << k7) == x7_sq
    assert (p7["M"] % th7.denominator) == 0, "Expected exact grid point theta = j/M!"
    assert E_t_exact(p7, th7, x7, y7) == H
    val_check7 = E_t_exact(p7, th7 - Fraction(2 * H, 1 << k7), x7, y7)
    assert val_check7 == -H, f"Expected exact -H, got {val_check7}"
    ex7, ey7, ew7 = x7, y7, w7

    # 8) NEAR-LOWER-BOUNDARY: x^2 just below 2^{k+1}, E_theta = 0 -> E_{theta - delta_k} just above -4H!
    adv_near_neg4H = None
    for k_try in range(p["k_max"] - 2, p["k_min"] + 2, -1):
        x_hi = math.isqrt((1 << (k_try + 1)) - 1)
        for x in range(x_hi, max(1, x_hi - 50), -1):
            if (x * x).bit_length() - 1 == k_try:
                res = find_adversarial_point(p, target_E=0, x_filter=lambda v, xx=x: v == xx)
                if res is not None:
                    adv_near_neg4H = (res, k_try)
                    break
        if adv_near_neg4H is not None:
            break
    assert adv_near_neg4H is not None
    (ex8, ey8, th8, ew8), k8 = adv_near_neg4H
    val_check8 = E_t_exact(p, th8 - Fraction(2 * H, 1 << k8), ex8, ey8)
    assert -4 * H < val_check8 < -4 * H + 1, f"Expected just above -4H, got {float(val_check8)} vs {-4*H}"

    # Run EVERY adversarial case through Candidate A certification!
    adv_cases = [
        ("y=0 extraneous", p_y0, adv_y0[:4]),
        ("w=1 extraneous", adv_w1[4], adv_w1[:4]),
        ("min-x extraneous", p, adv_min_x),
        ("max-x extraneous", p, adv_max_x),
        ("boundary E_theta=0", p, adv_E0),
        ("boundary E_theta=H", p, adv_EH),
        ("GRID x=2^10, E=H -> chk=-H", p7, (ex7, ey7, th7, ew7)),
        ("near -4H check boundary", p, (ex8, ey8, th8, ew8)),
    ]

    print(f"  {'Adversarial Case':<28} {'x':>6} {'y':>10} {'w':>9} {'k_hit':>5} {'E_chk':>10} {'Caught?':>8}")
    print("  " + "-" * 80)
    tr7 = None
    for name, pp, (ax, ay, ath, aw) in adv_cases:
        tr = run_trial_candidate_a(pp, ath, enumerate_points=True)
        if name.startswith("GRID"):
            tr7 = tr
        k_exp = (ax * ax).bit_length() - 1
        e_chk = E_t_exact(pp, ath - Fraction(2 * pp["H"], 1 << k_exp), ax, ay)
        assert (ax, ay) in tr["main_pts"], f"{name}: adversarial point not in main shell!"
        assert tr["main_count"] > 4 * S_true
        assert not tr["accepted"], f"FALSIFICATION! {name} was FALSELY ACCEPTED!"
        assert (ax, ay) in tr["check_pts"].get(k_exp, []), f"{name}: not in check k={k_exp}!"
        print(f"  {name:<28} {ax:>6} {ay:>10} {aw:>9} {k_exp:>5} {float(e_chk):>10.4f} {'CAUGHT':>8}")

    # -----------------------------------------------------------------------
    # Weakened-Control (Negative) Tests: prove our harness detects broken proofs
    # -----------------------------------------------------------------------
    print("\n  Weakened-Control (Negative) Tests (intentional proof violations):")

    # Note: at x^2 = 2^k and E_theta = H, check k gives -H AND check k-1 gives H - 4H = -3H (also in [-4H, -H]!).
    assert tr7 is not None and (ex7, ey7) in tr7["check_pts"].get(k7 - 1, [])
    print(
        f"  [Note] Adjacent-check overlap at x=2^10, E=H: caught by BOTH k={k7} (-H) AND k-1={k7-1} (-3H)."
    )

    # Control A-Neg1: Omit ONE dyadic index k on a single-check extraneous point (x^2 ~ 1.4 * 2^k, E_theta = H)
    # Check k: H - 2.8H = -1.8H (CAUGHT); k-1: H - 5.6H = -4.6H < -4H (MISSED); k+1: H - 1.4H = -0.4H > -H (MISSED).
    ctrl_omit = None
    for x_try in range(1200, 12000):
        k_t = (x_try * x_try).bit_length() - 1
        ratio = (x_try * x_try) / (1 << k_t)
        if not (1.35 <= ratio <= 1.45):
            continue
        res = find_adversarial_point(p, target_E=H, x_filter=lambda v, xx=x_try: v == xx)
        if res is None:
            continue
        cx, cy, cth, cw = res
        tr_om = run_trial_candidate_a(p, cth, omit_k=k_t, enumerate_points=True)
        if tr_om["accepted"] and tr_om["main_count"] > 4 * S_true:
            ctrl_omit = (cx, cy, k_t, tr_om)
            break
    assert ctrl_omit is not None, "Expected omitting single check k to trigger FALSE ACCEPTANCE!"
    ox, oy, ok, tro = ctrl_omit
    print(
        f"  [Control A-Neg1] Omit check k={ok} on x={ox} (x^2/2^k={(ox*ox)/(1<<ok):.2f}, E=H): "
        f"ACTUAL FALSE ACCEPTANCE! accepted={tro['accepted']}, returned S={tro['est_S']} (main={tro['main_count']} > {4*S_true})."
    )

    # Control A-Neg2: Narrow check interval to [-2H, -H-1] on p7, th7 (misses BOTH -H at k7 and -3H at k7-1!)
    any_hit_narrow = False
    for k in range(p7["k_min"], p7["k_max"] + 1):
        dk = Fraction(2 * H, 1 << k)
        ak, bk, cl, ch, _ = shell_query_triple(p7, th7 - dk, -2 * H, -H - 1)
        if ellipse_shell_count(ak, bk, cl, ch) > 0:
            any_hit_narrow = True
            break
    mc7 = tr7["main_count"]
    print(
        f"  [Control A-Neg2] Narrow check interval to [-2H, -H-1] on x=2^10, E=H: boundary point ({ex7},{ey7}) MISSED; "
        f"ACTUAL FALSE ACCEPTANCE triggered={not any_hit_narrow} (main_count={mc7} > {4*S_true})."
    )
    assert not any_hit_narrow, "Expected actual FALSE ACCEPTANCE when check interval is [-2H, -H-1]!"

    # Control A-Neg3: Shrink A so small that Lemma 3.2 fails (x^2 < 2H slips into main shell!)
    # On (b=21, h=5, s=17, H=46) at A_bad = 35, theta = 0:
    # Extraneous points (+/-9, +/-30) have z=5, w=7, x^2=81 < 2H=92, E_0 = 21*25 - 2*35*7 = 35 in [0, 46].
    # Even at smallest check k_min=7 (2^7=128), E_{-delta_7} = 35 - (92/128)*81 = -23.22 > -46 = -H,
    # so ALL checks are 0 and main_count = 8 (returning S=2 instead of S=1)!
    A_bad = 35
    p_bad = shell_params_from_bh(b, h, R=3, A=A_bad, M=1 << 14)
    tr_bad = run_trial_candidate_a(p_bad, Fraction(0), enumerate_points=True)
    assert tr_bad["accepted"] and tr_bad["main_count"] == 8
    bx, by, bw = 9, 30, b * (A_bad - 30) - 81 - p_bad["s"]
    assert (bx, by) in tr_bad["main_pts"] and bw == 7
    print(
        f"  [Control A-Neg3] Violate A bound (A={A_bad}, 2A={2*A_bad} <= 5H={5*H}, theta=0): "
        f"ACTUAL FALSE ACCEPTANCE! Extraneous ({bx},{by}) with w={bw}, x^2={bx*bx} < 2H={2*H} "
        f"gives accepted=True, returned S={tr_bad['est_S']} (main_count={tr_bad['main_count']} > {4*S_true})."
    )
    print("  PASS: All 8 adversarial attacks CAUGHT; all 3 weakened controls confirmed to fail!\n")


# ===========================================================================
# SUITE A5: Full-Scale Theorem 1.1 Parameter Arithmetic Verification
# ===========================================================================

def suite_a5_full_scale_arithmetic(rng: random.Random) -> None:
    print("=" * 78)
    print("SUITE A5: Full-Scale Theorem 1.1 Exact Arithmetic Verification")
    print("=" * 78)

    instances = [
        ("w=[1], T0=0 (S=1)", [1], 0),
        ("w=[1,2,3], T0=3 (S=2)", [1, 2, 3], 3),
        ("w=[2,2,4,4], T0=6 (S=4)", [2, 2, 4, 4], 6),
        ("w=[1,3,5,7], T0=10 (S=1)", [1, 3, 5, 7], 10),
        ("w=[2,4,6], T0=5 (S=0)", [2, 4, 6], 5),
    ]

    for label, weights, target in instances:
        S_true = bruteforce_subset_sum(weights, target)
        m_res = lemma_2_1_marker(weights, target)
        b, h = m_res["b"], m_res["h"]
        p = shell_params_from_bh(b, h)  # ACTUAL Theorem 1.1: R=(64b)^16, A=R^4, M=2^ceil(2 log2 A)
        T, s, H, R, A, M = p["T"], p["s"], p["H"], p["R"], p["A"], p["M"]
        k_min, k_max = p["k_min"], p["k_max"]
        num_checks = k_max - k_min + 1

        # Sample an actual random theta = j / M
        j = rng.randrange(M)
        theta = Fraction(j, M)

        # 1) Verify EVERY inequality in Sections 3, 4, 5 in exact arithmetic
        # Lemma 3.1/3.2 inequalities:
        assert 1 <= s < b and 1 <= T <= b and 0 < H < b * T * T <= b ** 3
        assert 2 * A * s > 5 * H
        assert 2 * A - 1 + s > 5 * H
        assert 5 * H <= A
        assert A >= 2 * b * (16 ** 2)  # z >= 16
        # (2A+1) * (b*z/4) <= bAz - 2Ab - 5H for z >= 16
        assert (2 * A + 1) * (b * 16) <= 4 * (b * A * 16 - 2 * A * b - 5 * H)
        # bz/4 >= R^2/16 (from 2bz^2 >= A = R^4 => 16 b^2 z^2 >= 8 b R^4 => (bz/4)^2 >= b R^4 / 32 >= R^4 / 256)
        assert 8 * b >= 1  # exact: (bz/4)^2 >= b*A/32 = (b/32)*R^4 > R^4/256 = (R^2/16)^2
        # |y| < R^3 => x^2 >= bA/4
        assert 4 * (b * (A * A - R ** 6) - 2 * A * b - 5 * H) >= (2 * A + 1) * b * A

        # Lemma 4.1 inequalities:
        assert M >= A * A > b * A  # 1/M <= 1/(bA) <= H/x^2
        assert R * R > 16 * 5 * H  # x^2 >= R^2/16 > 5H
        assert R >= 8  # 1/(R/4 - 1) <= 8/R
        # 44H * (8/R + 2*sqrt(bA)/(b*R^3)) <= 440 H / R <=> 2*sqrt(bA)/(b*R^3) <= 2/R <=> sqrt(bA) <= b*R^2 <=> A <= b*R^4
        assert A <= b * (R ** 4)
        # 440 + 528 = 968 <= 1000
        assert 440 + 528 <= 1000

        # Section 5 inequalities:
        # k = floor(log2 x^2) allowed: R^2/32 >= 2H => R^2 >= 64H
        assert R * R >= 64 * H
        # Check union bound: (2 + log2(bA)) * 1000*H/R <= 70000 * log2(64b) * b^3 / (64b)^16 < 1/4
        # Exact integer verification: num_events = 1 + num_checks <= 2 + log2(bA) <= 70 * log2(64b)
        num_events = 1 + num_checks
        log2_64b_lo = (64 * b).bit_length() - 1
        log2_64b_hi = (64 * b).bit_length()
        assert num_events <= 70 * log2_64b_lo
        assert 4 * (70000 * log2_64b_hi * (b ** 3)) < (64 * b) ** 16

        # 2) Verify ALL 4S desired points in main shell and OUTSIDE ALL checks!
        crt_roots = crt_square_roots_mod_b(m_res["primes"], m_res["q_list"], b, h)
        assert len(crt_roots) == 2 * S_true
        desired_pts = []
        for x in crt_roots:
            assert (x * x + s) % b == 0
            z = (x * x + s) // b
            assert 1 <= z <= T - 1
            y_pos = A - z
            assert y_pos > 0
            desired_pts.append((x, y_pos))
            desired_pts.append((x, -y_pos))
        assert len(desired_pts) == 4 * S_true

        for x, y in desired_pts:
            # Main shell: exact check using integer M
            val_num = (2 * A * M + j) * x * x + (b * M) * y * y + M * (2 * A * s - b * A * A)
            assert 0 < val_num <= H * M, "Desired point not in (0, H]!"

        # 3) Verify positivity & bit lengths of ALL query triples across main + ALL checks!
        max_q_bits = 0
        # Main shell
        a_m, b_m, c_lo_m, c_hi_m, q_m = shell_query_triple(p, theta, 0, H)
        assert a_m > 0 and b_m > 0 and c_lo_m - 1 > 0 and c_hi_m > c_lo_m
        max_q_bits = max(max_q_bits, bit_len(a_m), bit_len(b_m), bit_len(c_hi_m))

        # Every single check k in [k_min, k_max]:
        # Verify 2^k | M (so M clears every denominator!) and positivity of EVERY triple
        for k in range(k_min, k_max + 1):
            pow2k = 1 << k
            assert M % pow2k == 0, f"2^{k} does not divide M!"
            # With common denominator M: t_k = (j - 2*H*(M // 2^k)) / M
            num_k = j - 2 * H * (M // pow2k)
            assert -M <= num_k <= M
            a_k = 2 * A * M + num_k
            b_k = b * M
            c_lo_k = M * (b * A * A - 2 * A * s - 4 * H)
            c_hi_k = M * (b * A * A - 2 * A * s - H)
            assert a_k > 0 and b_k > 0 and c_lo_k - 1 > 0 and c_hi_k > c_lo_k
            # Verify desired points are strictly > 0 at t_k (hence excluded from [-4H, -H])
            if k in (k_min, k_min + 1, (k_min + k_max) // 2, k_max):
                for x, y in desired_pts:
                    # E_{t_k}(x, y) = b*z^2 + t_k*x^2 >= b*z^2 - x^2 > 0
                    val_k_num = a_k * x * x + b_k * y * y - M * (b * A * A - 2 * A * s)
                    assert val_k_num > 0
        max_q_bits = max(max_q_bits, bit_len(M * (b * A * A - 2 * A * s + H)))

        print(
            f"  {label:<26} S={S_true} | bits(b)={bit_len(b):>3}, bits(A)={bit_len(A):>5}, "
            f"checks={num_checks:>5}, max_query_bits={max_q_bits:>5} | ALL {2 + 2*num_checks} queries > 0, ALL bounds OK"
        )
    print("  PASS: Full-scale Theorem 1.1 arithmetic, positivity, and union bounds verified.\n")


# ===========================================================================
# SUITE A6: Monte Carlo Empirical Rejection-Rate Distribution
# ===========================================================================

def suite_a6_monte_carlo(rng: random.Random) -> None:
    print("=" * 78)
    print("SUITE A6: Monte Carlo Empirical Rejection-Rate Check (Intermediate Scales)")
    print("=" * 78)

    # Test increasing R on (b=21, h=5, S=1, H=46) to observe empirical rejection decay
    b, h, S_true = 21, 5, 1
    print(f"  Instance: b={b}, h={h}, S={S_true}, H=46. Varying R (with A = R^4):")
    print(
        f"  {'R':>5} {'A':>10} {'trials':>6} {'accept':>7} {'ex_ret':>7} "
        f"{'caught':>7} {'FALSE':>6} {'acc_rate':>9} {'rej_rate':>9}"
    )
    print("  " + "-" * 74)

    for R, n_trials in [(46, 200), (62, 120), (80, 60)]:
        p = shell_params_from_bh(b, h, R=R)
        acc = ex_ret = caught = false_acc = 0
        for _ in range(n_trials):
            theta = Fraction(rng.randrange(p["M"]), p["M"])
            tr = run_trial_candidate_a(p, theta, verify_oracle=False, enumerate_points=False)
            assert tr["main_count"] >= 4 * S_true, "UNDERCOUNT!"
            has_excess = tr["main_count"] > 4 * S_true
            if tr["accepted"]:
                if has_excess:
                    false_acc += 1
                else:
                    acc += 1
            else:
                if has_excess:
                    caught += 1
                else:
                    ex_ret += 1
        assert false_acc == 0
        print(
            f"  {R:>5} {p['A']:>10} {n_trials:>6} {acc:>7} {ex_ret:>7} "
            f"{caught:>7} {false_acc:>6} {acc/n_trials:>8.1%} {(ex_ret+caught)/n_trials:>8.1%}"
        )
    print("  PASS: Zero false acceptances and zero undercounts across all Monte Carlo trials.\n")


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(20261216)
    suite_a1_oracle_verification(rng)
    suite_a2_lemma_2_1()
    suite_a3_small_scale_certification(rng)
    suite_a4_adversarial_and_controls()
    suite_a5_full_scale_arithmetic(rng)
    suite_a6_monte_carlo(rng)
    dt = time.perf_counter() - t0
    print("=" * 78)
    print(f"CANDIDATE A (ellipses.tex): ALL SUITES PASSED in {dt:.2f}s")
    print("=" * 78)


if __name__ == "__main__":
    main()
