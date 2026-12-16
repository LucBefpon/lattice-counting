"""Independent exact verification and adversarial test suite for Candidate B
(inputs/reconstruction.md + inputs/paths.tex Lemma 2.2).

Re-implemented strictly from scratch directly from the written definitions in
inputs/paths.tex (Section 2) and inputs/reconstruction.md.
Uses only Python stdlib with exact integer/rational arithmetic.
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
    ellipse_shell_count,
    enumerate_ellipse_shell,
    factorize_trial,
    first_primes_above,
    least_prime_power_gt,
    tau_from_factors,
)


# ===========================================================================
# 1. Re-implementation of paths.tex Lemma 2.2 (lem:orient, l=1, r=3)
# ===========================================================================

def paths_lemma_2_2_orient(
    weights: List[int], target: int, l_val: int = 1, r_val: int = 3
) -> Dict:
    """Re-implementation of paths.tex Lemma 2.1 & Lemma 2.2 (lem:orient)."""
    n = len(weights)
    assert n >= 1 and all(w > 0 for w in weights)
    W = sum(weights)
    assert 0 <= target <= W
    assert l_val % 2 == 1 and r_val % 2 == 1 and 1 <= l_val < r_val
    assert math.gcd(l_val, r_val) == 1

    # Lemma 2.1 (Two markers): m = n + 2
    a = [4 * w for w in weights] + [1 - 4 * target, 1 - 4 * (W - target)]
    m = len(a)
    assert sum(a) == 2

    # Lemma 2.2: m distinct primes p_i > 3 not dividing l*r
    primes: List[int] = []
    cand = 5
    while len(primes) < m:
        if all(cand % d != 0 for d in range(2, math.isqrt(cand) + 1)):
            if (l_val * r_val) % cand != 0:
                primes.append(cand)
        cand += 2

    D = 100 * (W + 1)
    J = 2 * l_val * r_val
    q_list = [least_prime_power_gt(p, 1000 * m * D * J) for p in primes]
    b = 1
    for q in q_list:
        b *= q

    # Choose signed s_i coprime to p_i with prescribed residue mod J,
    # first allowed representative >= q_i * a_i / D
    s_list: List[int] = []
    for idx, (p, q, ai) in enumerate(zip(primes, q_list, a)):
        if idx < n:
            res_mod_J = 0
        elif idx == n:
            res_mod_J = (2 * r_val) % J
        else:
            res_mod_J = (2 * l_val) % J

        lo = ceil_div(q * ai, D)
        x0 = lo + ((res_mod_J - lo) % J)
        if x0 % p != 0:
            si = x0
        else:
            si = x0 + J
        assert si % p != 0
        assert si % J == res_mod_J
        assert q * ai <= D * si < q * ai + 2 * J * D
        s_list.append(si)

    h_terms = [si * (b // qi) for si, qi in zip(s_list, q_list)]
    C = sum(h_terms)

    return {
        "n": n, "m": m, "W": W, "D": D, "J": J,
        "l": l_val, "r": r_val,
        "a": a, "primes": primes, "q_list": q_list, "s_list": s_list,
        "h_terms": h_terms, "b": b, "C": C,
    }


def crt_oriented_roots(q_list: List[int], b: int, C: int) -> List[int]:
    """Enumerate ALL integers 0 < Y < C with b | Y*(C - Y) via CRT."""
    assert math.gcd(b, C) == 1
    m = len(q_list)
    # CRT idempotents e_i == 1 (mod q_i), 0 (mod b/q_i)
    e_list = []
    for qi in q_list:
        bi = b // qi
        inv = pow(bi, -1, qi)
        e_list.append((bi * inv) % b)

    sols: List[int] = []
    for mask in range(1 << m):
        Y = 0
        for i in range(m):
            if (mask >> i) & 1:
                Y = (Y + C * e_list[i]) % b
        if Y > b // 2:
            Y -= b
        assert (Y * (C - Y)) % b == 0
        if 0 < Y < C:
            sols.append(Y)
    sols.sort()
    return sols


def brute_unoriented_t_solutions(b: int, C: int) -> List[int]:
    """For small b, C (C even): all integers |t| <= C/2 with b | (C^2/4 - t^2)."""
    assert C % 2 == 0
    R = (C * C) // 4
    half = C // 2
    return [t for t in range(-half, half + 1) if (R - t * t) % b == 0]


# ===========================================================================
# 2. Core reconstruction.md shell parameters & oracle reduction
# ===========================================================================

def reconstruction_params(
    b: int,
    C: int,
    D: Optional[int] = None,
    M: Optional[int] = None,
    Y: Optional[int] = None,
    X_override: Optional[int] = None,
    use_full_scale: bool = False,
) -> Dict:
    """Build parameters for reconstruction.md (either full-scale or custom small-scale)."""
    assert C % 2 == 0 and C >= 2
    assert 0 < 2 * C < b < C * C, f"Need 0 < 2C < b < C^2, got b={b}, C={C}"
    R = (C * C) // 4
    X = C * C if X_override is None else X_override
    assert b * X > R and X >= 1, f"Need b*X > R: b={b}, X={X}, R={R}"
    E = X * X

    B_raw = max(256, b, C)
    B = 1 << (B_raw - 1).bit_length()
    assert B >= B_raw and (B & (B - 1)) == 0

    if use_full_scale:
        assert X_override is None
        M = B ** 1024
        D = 32 * B * B
        Y = B * B * (B ** 512)
        Z_bound = B ** 6
    else:
        assert D is not None and M is not None
        assert M % 2 == 0
        if Y is None:
            # Guarantee |t| <= Y for both main shell (m*t^2 <= H+E) and guards ((m-2E/d^2)*t^2 <= H)
            Y = max(D, b * (math.isqrt(M) + 2))
        # Exact decoding bound for |t| < D:
        # |A - bX| = (b*X - R) + t^2 <= (b*X - R) + (D-1)^2
        Z_bound = ceil_div(2 * ((b * X - R) + (D - 1) * (D - 1) + ceil_div(E, M)), b)

    # Guard scales d = D, 2D, 4D, ... up through Y
    d_list: List[int] = []
    d = D
    while d <= Y:
        d_list.append(d)
        d *= 2
    assert len(d_list) >= 1 and 2 * d_list[-1] > Y

    return {
        "b": b, "C": C, "R": R, "X": X, "E": E,
        "B": B, "D": D, "M": M, "Y": Y, "Z_bound": Z_bound,
        "d_list": d_list,
    }


def eval_e_from_wt(p: Dict, m: int, w: int, t: int) -> Tuple[int, int, int, int, int]:
    """Given (w, t), return (e, z, x, A, H) and cross-check both formulas for e."""
    b, R, X = p["b"], p["R"], p["X"]
    assert m % 2 == 0
    H = (m * m * b * b) // 4 + m * (R - b * X)
    z = w - (m * b) // 2
    x = z + X
    A = R - t * t
    e1 = z * z - m * (A - b * x)
    e2 = w * w + m * t * t - H
    assert e1 == e2, f"Formula mismatch: {e1} != {e2}"
    return e1, z, x, A, H


def run_trial_candidate_b(
    p: Dict,
    m: int,
    verify_oracle: bool = False,
    enumerate_points: bool = False,
    omit_d: Optional[int] = None,
    guard_lo_mult: int = -8,
    guard_hi_shift: int = 0,
) -> Dict:
    """Run one complete trial of reconstruction.md for even scale m."""
    assert m % 2 == 0
    b, R, X, E = p["b"], p["R"], p["X"], p["E"]
    H = (m * m * b * b) // 4 + m * (R - b * X)

    # Main shell: H <= w^2 + m*t^2 <= H + E
    main_count = ellipse_shell_count(1, m, H, H + E, verify=verify_oracle)
    main_pts = enumerate_ellipse_shell(1, m, H, H + E) if enumerate_points else None
    if main_pts is not None:
        assert len(main_pts) == main_count

    # Guard shells: guard_lo_mult*E <= e - 2E*t^2/d^2 <= -E + guard_hi_shift
    guard_counts: Dict[int, int] = {}
    guard_pts: Dict[int, List[Tuple[int, int]]] = {}
    rejected = False
    for d in p["d_list"]:
        if omit_d is not None and d == omit_d:
            continue
        d2 = d * d
        a_g = d2
        b_g = m * d2 - 2 * E
        c_lo = (H + guard_lo_mult * E) * d2
        c_hi = (H - E + guard_hi_shift) * d2
        cnt = ellipse_shell_count(a_g, b_g, c_lo, c_hi, verify=verify_oracle)
        guard_counts[d] = cnt
        if cnt > 0:
            rejected = True
        if enumerate_points and (cnt > 0 or math.isqrt(c_hi // b_g) <= 5_000):
            pts = enumerate_ellipse_shell(a_g, b_g, c_lo, c_hi)
            assert len(pts) == cnt
            if pts:
                guard_pts[d] = pts

    return {
        "m": m,
        "H": H,
        "main_count": main_count,
        "est_S": (main_count - 4) // 4,
        "est_rem": (main_count - 4) % 4,
        "accepted": not rejected,
        "guard_counts": guard_counts,
        "main_pts": main_pts,
        "guard_pts": guard_pts,
    }


# ===========================================================================
# SUITE B1: paths.tex Lemma 2.2 (lem:orient, l=1, r=3) Exact Verification
# ===========================================================================

def suite_b1_paths_lemma_2_2() -> None:
    print("=" * 78)
    print("SUITE B1: paths.tex Lemma 2.2 (lem:orient, l=1, r=3) Exact Verification")
    print("=" * 78)

    # First check worked examples from paths.tex Section 3.1 (lines 295-303)
    ex1 = [Y for Y in range(1, 32) if (Y * (32 - Y)) % 35 == 0]
    assert ex1 == [7, 25] and [Y for Y in ex1 if Y % 3 == 0] == []
    ex2 = [Y for Y in range(1, 22) if (Y * (22 - Y)) % 35 == 0]
    assert ex2 == [7, 15] and [Y for Y in ex2 if Y % 3 == 0] == [15]
    print("  PASS: Worked examples in paths.tex Sec. 3.1 (C=32,b=35 and C=22,b=35) verified.")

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
        ("equal weights [1]*4, T0=2 (S=6)", [1, 1, 1, 1], 2),
        ("equal weights [3]*5, T0=9 (S=10)", [3, 3, 3, 3, 3], 9),
        ("large S: [1]*8, T0=4 (S=70)", [1] * 8, 4),
        ("asymmetric, multi-sol", [1, 1, 2, 5, 10, 100], 12),
    ]

    print(f"  {'Instance':<34} {'S':>3} {'unor':>4} {'or':>3} {'t_cnt':>5} {'bits(b)':>8} {'max_err':>10}")
    print("  " + "-" * 74)
    for name, weights, target in ss_instances:
        S_true = bruteforce_subset_sum(weights, target)
        res = paths_lemma_2_2_orient(weights, target, l_val=1, r_val=3)
        b, C, D, a, h_terms = res["b"], res["C"], res["D"], res["a"], res["h_terms"]
        m = res["m"]

        # Structural promises
        assert C % 2 == 0 and C > 0
        assert 0 < 2 * C < b < C * C, f"Failed 0 < 2C < b < C^2"
        assert math.gcd(b, C) == 1
        assert all(p > 3 and p % 3 != 0 for p in res["primes"])

        # Exhaustive check over all 2^m subsets I
        max_err = Fraction(0)
        unoriented_from_subsets = []
        oriented_from_subsets = []
        for mask in range(1 << m):
            h_I = 0
            a_I = 0
            for i in range(m):
                if (mask >> i) & 1:
                    h_I += h_terms[i]
                    a_I += a[i]
            err = Fraction(D * h_I - b * a_I, b)
            assert Fraction(0) <= err < Fraction(1, 500), f"Error {err} out of [0, 1/500)"
            if err > max_err:
                max_err = err
            assert abs(h_I) * 2 < b, f"|h(I)| >= b/2"
            assert (h_I * (C - h_I)) % b == 0
            if 0 < h_I < C:
                assert a_I == 1
                unoriented_from_subsets.append(h_I)
                if h_I % 3 == 0 and (C - h_I) % 1 == 0:
                    oriented_from_subsets.append(h_I)
                    # Must contain marker 1 (index n) and NOT marker 2 (index n+1)
                    assert ((mask >> res["n"]) & 1) == 1
                    assert ((mask >> (res["n"] + 1)) & 1) == 0
                else:
                    assert ((mask >> res["n"]) & 1) == 0
                    assert ((mask >> (res["n"] + 1)) & 1) == 1
            else:
                assert a_I != 1

        # Independent CRT check
        crt_Y = crt_oriented_roots(res["q_list"], b, C)
        assert sorted(unoriented_from_subsets) == crt_Y
        assert len(crt_Y) == 2 * S_true
        crt_oriented = [Y for Y in crt_Y if Y % 3 == 0 and (C - Y) % 1 == 0]
        assert sorted(oriented_from_subsets) == crt_oriented
        assert len(crt_oriented) == S_true

        # Shifted R - t^2 check: t = Y - C/2 for Y in {0, C} U crt_Y
        R = (C * C) // 4
        half = C // 2
        t_sols = [-half] + [Y - half for Y in crt_Y] + [half]
        assert len(t_sols) == len(set(t_sols)) == 2 * S_true + 2
        for t in t_sols:
            assert abs(t) <= half
            assert (R - t * t) % b == 0
        # Explicitly check endpoints
        assert -half in t_sols and half in t_sols and (R - half * half) == 0

        print(
            f"  {name:<34} {S_true:>3} {len(crt_Y):>4} {len(crt_oriented):>3} "
            f"{len(t_sols):>5} {bit_len(b):>8} {float(max_err):>10.2e}"
        )
    print("  PASS: All Lemma 2.2 instances verified exhaustively (unoriented 2S, oriented S, shifted 2S+2).\n")


# ===========================================================================
# SUITE B2: Exact Small/Medium-Scale End-to-End Trials & Pointwise Audit
# ===========================================================================

def choose_small_params_candidate_b(
    b: int, C: int, X_override: Optional[int] = None, M_floor: int = 0
) -> Dict:
    """Choose small valid (D, M, Y) satisfying ALL decoding and guard conditions."""
    R = (C * C) // 4
    X = C * C if X_override is None else X_override
    assert b * X > R and X >= 1
    E = X * X
    # Need 8 * b^2 * E < D^4 (no zero exception) and D even and D > C
    D = max(C + 2, 8)
    if D % 2 == 1:
        D += 1
    while D ** 4 <= 8 * b * b * E:
        D += 2
    # Need decoding for |t| < D: Z_bound^2 < M and E < M and M*b/2 > X and H > 8E
    Z_bound = ceil_div(2 * ((b * X - R) + (D - 1) * (D - 1) + 1), b)
    M_min = max(
        M_floor,
        Z_bound * Z_bound + 10,
        E + 10,
        ceil_div(4 * X, b) + 10,
        4 * E // (D * D) + 10,
    )
    M = M_min if M_min % 2 == 0 else M_min + 1
    while True:
        H_lo = (M * M * b * b) // 4 + M * (R - b * X)
        Zb = ceil_div(2 * ((b * X - R) + (D - 1) * (D - 1) + ceil_div(E, M)), b)
        if H_lo > 8 * E + 10 and Zb * Zb < M and (M * b) // 2 > X:
            break
        M += 2
    return reconstruction_params(b, C, D=D, M=M, X_override=X_override)


def audit_points_candidate_b(p: Dict, S_true: int, desired_t: List[int], trial: Dict) -> Tuple[int, int, int]:
    """Exhaustively audit EVERY main point and EVERY guard point against reconstruction.md."""
    b, C, R, X, E, D, Y = p["b"], p["C"], p["R"], p["X"], p["E"], p["D"], p["Y"]
    m = trial["m"]

    # Expected 4S + 4 desired points (w, t): for each admissible t, x = (R - t^2)/b,
    # z = x - X, w = +/- (z + m*b//2)
    expected_desired = set()
    for t in desired_t:
        A = R - t * t
        assert A % b == 0
        x = A // b
        assert 0 <= x <= X
        z = x - X
        w_pos = z + (m * b) // 2
        assert w_pos > 0
        expected_desired.add((w_pos, t))
        expected_desired.add((-w_pos, t))
    assert len(expected_desired) == 4 * S_true + 4

    # 1) Audit EVERY main shell point
    small_t_pts = set()
    large_t_pts = []
    for w, t in trial["main_pts"]:
        e, z, x, A, H = eval_e_from_wt(p, m, w, t)
        assert 0 <= e <= E
        assert abs(t) <= Y, f"Main point |t|={abs(t)} > Y={Y}!"
        if abs(t) < D:
            small_t_pts.add((w, t))
            assert w != 0, f"Forbidden w=0 point in |t|<D: (w={w}, t={t})"
            # Apply symmetry w -> |w| to verify decoding inequality on w >= 0 branch
            w_abs = abs(w)
            z_pos = w_abs - (m * b) // 2
            x_pos = z_pos + X
            assert abs(z_pos) <= p["Z_bound"], f"|z|={abs(z_pos)} > Z_bound={p['Z_bound']}"
            assert abs(z_pos * z_pos - e) < m
            assert z_pos * z_pos == e, f"Decoding failed: z^2={z_pos*z_pos} != e={e}"
            assert A == b * x_pos, f"Decoding failed: A={A} != b*x={b*x_pos}"
            assert 0 <= x_pos <= 2 * X and A >= 0
        else:
            large_t_pts.append((w, t))
            # Must be caught by guard d with d <= |t| < 2d
            d_hit = None
            for d in p["d_list"]:
                if d <= abs(t) < 2 * d:
                    d_hit = d
                    break
            assert d_hit is not None, f"No guard d covers |t|={abs(t)}!"
            assert (w, t) in trial["guard_pts"].get(d_hit, []), (
                f"CERTIFICATION FAILURE: main point (w={w}, t={t}) missed by guard d={d_hit}!"
            )

    assert small_t_pts == expected_desired, (
        f"Desired point set mismatch! got {len(small_t_pts)}, expected {len(expected_desired)}"
    )

    # 2) Audit EVERY guard point across EVERY guard d
    total_guard_pts = 0
    for d, pts in trial["guard_pts"].items():
        for w, t in pts:
            e, z, x, A, H = eval_e_from_wt(p, m, w, t)
            assert abs(t) <= Y, f"Guard point |t|={abs(t)} > Y={Y}!"
            shifted = e - Fraction(2 * E * t * t, d * d)
            assert -8 * E <= shifted <= -E, f"Guard point out of [-8E, -E]: {shifted}"
            # Verify desired points NEVER appear in any guard
            assert (w, t) not in expected_desired, "Desired point hit a guard!"

            # NO ZERO EXCEPTION & EXACT FACTORIZATION N = h(h + 2bz + b^2 m)
            K = A - b * X
            N = K * K - b * b * e
            if abs(t) <= D // 2:
                assert 2 * e <= -E, f"|t|<=D/2 but e={e} > -E/2"
            else:
                assert K * K >= t ** 4
                assert b * b * e * D * D <= 2 * b * b * E * t * t
                assert 2 * b * b * E * t * t < (t ** 4) * D * D
            assert N > 0, f"ZERO EXCEPTION VIOLATION: N={N} <= 0 at (w={w},t={t},d={d})!"

            h = A - b * x
            assert h != 0, f"h=0 in guard at (w={w},t={t},d={d})!"
            factored = h * (h + 2 * b * z + b * b * m)
            assert N == factored, f"Factorization mismatch: N={N} != {factored}"
            # Uniqueness of x and m given (t, d, e, h):
            assert (A - h) % b == 0 and (A - h) // b == x
            assert (z * z - e) % h == 0 and (z * z - e) // h == m
            total_guard_pts += 1

    return len(large_t_pts), total_guard_pts, len(expected_desired)


def suite_b2_small_scale_trials(rng: random.Random) -> None:
    print("=" * 78)
    print("SUITE B2: Candidate B Small/Medium-Scale Trials & Full Pointwise Audit")
    print("=" * 78)

    # Curated + discovered (b, C) pairs with C even, 0 < 2C < b < C^2, gcd(b,C)=1
    # covering S = 0, 1, 2, 3
    bc_pairs: List[Tuple[str, int, int]] = [
        ("S=0, (b=9, C=4)", 9, 4),
        ("S=0, (b=15, C=4) tight b<C^2", 15, 4),
        ("S=0, (b=17, C=6)", 17, 6),
        ("S=1, (b=21, C=10) tight 2C<b", 21, 10),
        ("S=1, (b=35, C=12)", 35, 12),
        ("S=1, (b=33, C=14)", 33, 14),
        ("S=1, (b=55, C=16)", 55, 16),
    ]
    # Include explicit S=2 (b=105, C=44) and find small S=3 pair
    bc_pairs.append(("S=2, (b=105, C=44)", 105, 44))
    found_s3 = None
    for b in [3 * 5 * 7 * 11, 3 * 5 * 7 * 13]:
        for C in range(20, b // 2, 2):
            if C * C <= b or math.gcd(b, C) != 1:
                continue
            t_sols = brute_unoriented_t_solutions(b, C)
            if len(t_sols) >= 8:  # S >= 3
                found_s3 = (f"S={(len(t_sols)-2)//2}, (b={b}, C={C})", b, C)
                break
        if found_s3:
            break
    if found_s3:
        bc_pairs.append(found_s3)

    print(
        f"  {'Instance':<30} {'S':>2} {'D':>4} {'M':>10} {'#d':>3} {'trials':>6} "
        f"{'acc':>4} {'ex_rt':>5} {'cght':>4} {'g_pts':>6} {'FALSE':>5}"
    )
    print("  " + "-" * 86)

    total_trials = 0
    total_guard_points_checked = 0
    for label, b, C in bc_pairs:
        desired_t = brute_unoriented_t_solutions(b, C)
        assert len(desired_t) >= 2 and len(desired_t) % 2 == 0
        S_true = (len(desired_t) - 2) // 2

        # For huge C (e.g. S=2, S=3), literal X=C^2 has huge E=C^4; use tight valid X=floor(R/b)+1
        # when C >= 20, and literal X=C^2 for all C <= 16 (clearly labeled).
        X_ov = None if C <= 16 else ((C * C) // (4 * b) + 1)
        p = choose_small_params_candidate_b(b, C, X_override=X_ov)
        if X_ov is not None:
            label = f"{label} [X={X_ov}]"
        max_t_est = b * math.isqrt(2 * p["M"])
        n_trials = 30 if max_t_est < 3_000 else (10 if max_t_est < 30_000 else 4)
        verify_dual = False  # enable only on trial 0 of very small instances below

        acc = ex_ret = caught = false_acc = g_pts_sum = 0
        for idx in range(n_trials):
            if idx == 0:
                m = p["M"]
            elif idx == 1:
                m = 2 * p["M"] - 2
            else:
                m = p["M"] + 2 * rng.randrange(p["M"] // 2)
            v_dual = (idx == 0 and (p["M"] * b) < 160_000)
            tr = run_trial_candidate_b(
                p, m, verify_oracle=v_dual, enumerate_points=True
            )
            n_extra_main, n_g_pts, n_des = audit_points_candidate_b(p, S_true, desired_t, tr)
            g_pts_sum += n_g_pts
            assert tr["main_count"] >= 4 * S_true + 4, "UNDERCOUNT!"
            if tr["accepted"]:
                if tr["est_S"] != S_true or tr["est_rem"] != 0 or n_extra_main > 0:
                    false_acc += 1
                else:
                    acc += 1
            else:
                if n_extra_main > 0:
                    caught += 1
                else:
                    ex_ret += 1
            total_trials += 1

        total_guard_points_checked += g_pts_sum
        print(
            f"  {label:<30} {S_true:>2} {p['D']:>4} {p['M']:>10} {len(p['d_list']):>3} {n_trials:>6} "
            f"{acc:>4} {ex_ret:>5} {caught:>4} {g_pts_sum:>6} {false_acc:>5}"
        )
        assert false_acc == 0, f"FALSE ACCEPTANCE in {label}!"

    print(
        f"  PASS: {total_trials} trials & {total_guard_points_checked} guard lattice points audited; "
        f"ALL had N>0, h!=0, exact N=h(h+2bz+b^2 m); 0 false acceptances.\n"
    )

    # -----------------------------------------------------------------------
    # Suite B2b: High-M Accepted / Extra-Retry / Caught-Excess Distribution!
    # -----------------------------------------------------------------------
    print("  Suite B2b: Accepted-Regime Monte Carlo & Exact Decoding (acc / ex_rt / caught):")
    print(
        f"  {'Regime':<34} {'S':>2} {'X':>3} {'E':>4} {'M':>12} {'trials':>6} "
        f"{'acc':>4} {'ex_rt':>5} {'cght':>4} {'FALSE':>5}"
    )
    print("  " + "-" * 86)
    acc_regimes = [
        # Literal X = C^2, E = X^2 at high M where 7*pi*E/(4*sqrt(M)) << 1 -> ACCEPTED trials!
        ("Literal X=C^2: S=0 (9,4)", 9, 4, None, 500_000_000, 10),
        ("Literal X=C^2: S=0 (15,4)", 15, 4, None, 500_000_000, 8),
        # Tight-X (X = floor(R/b)+1) preserving every algebraic invariant across S=0,1,2
        ("Tight X=2: S=1 (21,10)", 21, 10, 2, 400_000, 80),
        ("Tight X=2: S=1 (35,12)", 35, 12, 2, 400_000, 60),
        ("Tight X=5: S=2 (105,44)", 105, 44, 5, 2_000_000, 20),
    ]
    for r_label, b, C, X_ov, M_fl, n_tr in acc_regimes:
        desired_t = brute_unoriented_t_solutions(b, C)
        S_true = (len(desired_t) - 2) // 2
        p = choose_small_params_candidate_b(b, C, X_override=X_ov, M_floor=M_fl)
        acc = ex_ret = caught = false_acc = 0
        for idx in range(n_tr):
            m = p["M"] + 2 * rng.randrange(p["M"] // 2)
            # Audit first 2 trials with full point enumeration, rest fast oracle
            do_enum = idx < 2
            tr = run_trial_candidate_b(p, m, verify_oracle=False, enumerate_points=do_enum)
            if do_enum:
                audit_points_candidate_b(p, S_true, desired_t, tr)
            assert tr["main_count"] >= 4 * S_true + 4, "UNDERCOUNT!"
            has_excess = tr["main_count"] > 4 * S_true + 4
            if tr["accepted"]:
                if has_excess or tr["est_S"] != S_true or tr["est_rem"] != 0:
                    false_acc += 1
                else:
                    acc += 1
            else:
                if has_excess:
                    caught += 1
                else:
                    ex_ret += 1
        assert false_acc == 0, f"FALSE ACCEPTANCE in {r_label}!"
        assert acc > 0, f"Expected at least one accepted trial in {r_label}!"
        print(
            f"  {r_label:<34} {S_true:>2} {p['X']:>3} {p['E']:>4} {p['M']:>12} {n_tr:>6} "
            f"{acc:>4} {ex_ret:>5} {caught:>4} {false_acc:>5}"
        )
    print("  PASS: Accepted, extra-retry, and caught-excess regimes verified with 0 false acceptances.\n")


# ===========================================================================
# SUITE B3: Adversarial Boundary & Weakened-Control Tests for Candidate B
# ===========================================================================

def construct_scale_for_te(
    p: Dict, t: int, e: int, m_lo: int, m_hi: int
) -> Optional[Tuple[int, int, int, int]]:
    """Find an EVEN scale m in [m_lo, m_hi) and integer (w, x, h) such that
    (w, t) achieves the exact residual e = z^2 - m*(A - b*x) = w^2 + m*t^2 - H.

    Uses the EXACT divisor identity N = K^2 - b^2 * e = h * u, where:
      m = (h + u - 2*K) / b^2,  w = (u - h) / (2*b).
    Returns (m, w, h, N).
    """
    b, R, X = p["b"], p["R"], p["X"]
    A = R - t * t
    K = A - b * X
    N = K * K - b * b * e
    if N <= 0:
        return None
    # Factor N (small/medium in adversarial tests) and generate divisors
    facs = factorize_trial(N)
    divs = [1]
    for pr, ex in facs:
        new_divs = []
        pe = 1
        for _ in range(ex + 1):
            for d in divs:
                new_divs.append(d * pe)
            pe *= pr
        divs = new_divs

    b2 = b * b
    for h_abs in divs:
        for sign in (1, -1):
            h = sign * h_abs
            u = N // h
            num_m = h + u - 2 * K
            if num_m % b2 != 0:
                continue
            m = num_m // b2
            if m % 2 != 0 or not (m_lo <= m < m_hi):
                continue
            num_w = u - h
            if num_w % (2 * b) != 0:
                continue
            w = num_w // (2 * b)
            # Verify exact match
            e_chk, z_chk, x_chk, A_chk, _ = eval_e_from_wt(p, m, w, t)
            assert e_chk == e and A_chk - b * x_chk == h
            return m, w, h, N
    return None


def suite_b3_adversarial_and_controls() -> None:
    print("=" * 78)
    print("SUITE B3: Candidate B Adversarial Boundary & Weakened-Control Tests")
    print("=" * 78)

    # Base instance with S = 1: (b = 21, C = 10) -> R=25, X=100, E=10000
    # Wait: even faster S = 1 instance? (b=21, C=10): D^4 > 8*441*10000 = 3.5e7 => D=78.
    # Also use S = 0 instance (b=9, C=4): R=4, X=16, E=256, D=22, M=26000 (super fast!)
    b, C = 9, 4
    desired_t = brute_unoriented_t_solutions(b, C)
    S_true = (len(desired_t) - 2) // 2
    assert S_true == 0 and desired_t == [-2, 2]
    p = choose_small_params_candidate_b(b, C)
    D, M, E = p["D"], p["M"], p["E"]
    print(f"  Base S=0 instance: b={b}, C={C}, X={p['X']}, E={E}, D={D}, M={M}, d_list={p['d_list']}")

    # Note: for a main point at |t| = d to exist for m in [M, 2M), we need (K(d)^2 / b^2) >= M,
    # i.e. d^2 / b >= sqrt(M). Find the first guard d_adv in d_list where a main point exists at |t|=d_adv, e=E!
    adv_d_E = None
    d_adv_hit = None
    for d_try in p["d_list"]:
        res = construct_scale_for_te(p, t=d_try, e=E, m_lo=M, m_hi=2 * M)
        if res is not None:
            adv_d_E = (d_try, res)
            d_adv_hit = d_try
            break
    # If exact e=E didn't hit an even m in [M, 2M) for this specific M, adjust M_adv slightly around m
    if adv_d_E is None:
        for d_try in p["d_list"]:
            res = construct_scale_for_te(p, t=d_try, e=E, m_lo=M, m_hi=100 * M)
            if res is not None:
                m_found = res[0]
                M_custom = (m_found // 2) * 2
                # Choose M_c <= m_found < 2*M_c
                M_c = max(M, (m_found // 4) * 2 + 2)
                if M_c % 2 == 1:
                    M_c += 1
                p = reconstruction_params(b, C, D=D, M=M_c)
                M = M_c
                adv_d_E = (d_try, res)
                d_adv_hit = d_try
                break
    assert adv_d_E is not None, "Could not construct |t|=d, e=E boundary scale!"
    t1, (m1, w1, h1, N1) = adv_d_E
    print(f"  Adjusted/selected M={M}, d_list={p['d_list']}")

    # 1) |t| = d_adv, e = E -> shifted value in guard d_adv is EXACTLY -E!
    tr1 = run_trial_candidate_b(p, m1, enumerate_points=True)
    assert (w1, t1) in tr1["main_pts"]
    assert not tr1["accepted"]
    assert (w1, t1) in tr1["guard_pts"][t1]
    sh1 = E - Fraction(2 * E * t1 * t1, t1 * t1)
    assert sh1 == -E
    audit_points_candidate_b(p, S_true, desired_t, tr1)
    print(f"  [Adv B1] |t|=d={t1}, e=E={E}: m={m1}, shifted={sh1} (EXACT -E) -> CAUGHT by d={t1}")

    # 2) |t| = 2*d - 1, e = 0 -> shifted value in guard d is JUST ABOVE -8E!
    adv_2dm1 = None
    for d_try in p["d_list"]:
        t_try = 2 * d_try - 1
        res = construct_scale_for_te(p, t=t_try, e=0, m_lo=M, m_hi=2 * M)
        if res is not None:
            adv_2dm1 = (d_try, t_try, res)
            break
    if adv_2dm1 is None:
        # Search small e in [0, 5] if e=0 has no factor matching [M, 2M)
        for d_try in p["d_list"]:
            t_try = 2 * d_try - 1
            for e_try in range(0, 20):
                res = construct_scale_for_te(p, t=t_try, e=e_try, m_lo=M, m_hi=2 * M)
                if res is not None:
                    adv_2dm1 = (d_try, t_try, e_try, res)
                    break
            if adv_2dm1:
                break
    assert adv_2dm1 is not None, "Could not construct |t|=2d-1 near -8E boundary!"
    if len(adv_2dm1) == 3:
        d2, t2, (m2, w2, h2, N2) = adv_2dm1
        e2 = 0
    else:
        d2, t2, e2, (m2, w2, h2, N2) = adv_2dm1
    tr2 = run_trial_candidate_b(p, m2, enumerate_points=True)
    assert (w2, t2) in tr2["main_pts"]
    assert not tr2["accepted"]
    assert (w2, t2) in tr2["guard_pts"][d2]
    sh2 = e2 - Fraction(2 * E * t2 * t2, d2 * d2)
    assert -8 * E < sh2 < -7 * E
    audit_points_candidate_b(p, S_true, desired_t, tr2)
    print(
        f"  [Adv B2] |t|=2d-1={t2} (d={d2}), e={e2}: m={m2}, shifted={float(sh2):.3f} "
        f"(vs -8E={-8*E}) -> CAUGHT by d={d2}"
    )

    # 3) |t| = 2*d_adv, e = E (next dyadic boundary!)
    adv_2d = None
    for d_try in p["d_list"][1:]:
        res = construct_scale_for_te(p, t=d_try, e=E, m_lo=M, m_hi=2 * M)
        if res is not None and d_try != t1:
            adv_2d = (d_try, res)
            break
    if adv_2d is not None:
        t3, (m3, w3, h3, N3) = adv_2d
        tr3 = run_trial_candidate_b(p, m3, enumerate_points=True)
        assert (w3, t3) in tr3["main_pts"] and not tr3["accepted"]
        assert (w3, t3) in tr3["guard_pts"][t3]
        audit_points_candidate_b(p, S_true, desired_t, tr3)
        print(f"  [Adv B3] Next dyadic |t|=d={t3}, e=E={E}: m={m3}, shifted=-E -> CAUGHT by d={t3}")

    # 4) Boundary |t| = D/2 and |t| = D/2 + 1 guard points!
    #    Check BOTH sides of the Case 1 / Case 2 split in the N > 0 proof!
    for case_label, t_bdy in [("Case 1 bdy |t|=D/2", D // 2), ("Case 2 bdy |t|=D/2+1", D // 2 + 1)]:
        # Guard d = D interval for e is [-8E + 2E*t^2/D^2, -E + 2E*t^2/D^2]
        e_lo = ceil_div(-8 * E * D * D + 2 * E * t_bdy * t_bdy, D * D)
        e_hi = (-E * D * D + 2 * E * t_bdy * t_bdy) // (D * D)
        K_bdy = (p["R"] - t_bdy * t_bdy) - b * p["X"]
        # Verify N > 0 for EVERY SINGLE INTEGER e in [e_lo, e_hi]!
        min_N = None
        for e_val in range(e_lo, e_hi + 1):
            N_val = K_bdy * K_bdy - b * b * e_val
            assert N_val > 0, f"N <= 0 at {case_label}, e={e_val}!"
            if min_N is None or N_val < min_N:
                min_N = N_val
        # Also verify the exact proof inequality for this case
        if t_bdy <= D // 2:
            assert 2 * e_hi <= -E
        else:
            assert K_bdy * K_bdy >= t_bdy ** 4
            assert 2 * b * b * E * t_bdy * t_bdy < (t_bdy ** 4) * D * D
        print(
            f"  [Adv B4] {case_label} (t={t_bdy}): ALL {e_hi - e_lo + 1} guard integers "
            f"e in [{e_lo}, {e_hi}] satisfy N >= {min_N} > 0!"
        )

    # 5) Check exact boundary |t| = D with e = E on a tightly-tuned M where m is valid for |t| < D
    #    (For |t| < D: max true z^2 is (K(D-1)/b)^2. For b=9, C=4, D=22: |K(21)|=581, 581/9=64.5, 65^2=4225;
    #     |K(22)|=624, N(22, 256) = 624^2 - 81*256 = 368640, (N+1+2*624)/81 = 4566 > 4225!)
    #    Let's test if an actual extraneous point at |t| = D, e = E exists at M_tight ~ 4300!
    K_D = p["R"] - D * D - b * p["X"]
    N_DE = K_D * K_D - b * b * E
    res_D = construct_scale_for_te(p, t=D, e=E, m_lo=4230, m_hi=5000)
    if res_D is not None:
        mD, wD, hD, ND = res_D
        p_tight = reconstruction_params(b, C, D=D, M=mD)
        trD = run_trial_candidate_b(p_tight, mD, enumerate_points=True)
        assert (wD, D) in trD["main_pts"] and not trD["accepted"]
        assert (wD, D) in trD["guard_pts"][D]
        print(f"  [Adv B5] Tight |t|=D={D}, e=E={E}: m={mD}, shifted=-E -> CAUGHT by d=D={D}!")

    # 6) Desired endpoints t = +/- C/2 have e = E (main boundary) and never hit guards
    #    Check on an accepted scale for literal X=C^2 S=0 (9,4) and tight-X S=1 (21,10) & S=2 (105,44)!
    for lbl, bb, CC, X_ov, M_fl in [
        ("Literal X=C^2 S=0 (9,4)", 9, 4, None, 500_000_000),
        ("Tight X=2 S=1 (21,10)", 21, 10, 2, 400_000),
        ("Tight X=5 S=2 (105,44)", 105, 44, 5, 2_000_000),
    ]:
        pp = choose_small_params_candidate_b(bb, CC, X_override=X_ov, M_floor=M_fl)
        dt = brute_unoriented_t_solutions(bb, CC)
        SS = (len(dt) - 2) // 2
        acc_m = None
        for step in range(200):
            m_try = pp["M"] + 2 * step
            tr = run_trial_candidate_b(pp, m_try, enumerate_points=False)
            if tr["accepted"]:
                tr_full = run_trial_candidate_b(pp, m_try, enumerate_points=True)
                acc_m = (m_try, tr_full)
                break
        assert acc_m is not None, f"Could not find accepted scale for {lbl}"
        m_ok, tr_ok = acc_m
        assert tr_ok["main_count"] == 4 * SS + 4 and tr_ok["est_S"] == SS and tr_ok["est_rem"] == 0
        # Check the 4 endpoint points t = +/- C/2 have e == E exactly
        ep_pts = [(w, t) for (w, t) in tr_ok["main_pts"] if abs(t) == CC // 2]
        assert len(ep_pts) == 4
        for w, t in ep_pts:
            e_v, z_v, x_v, A_v, _ = eval_e_from_wt(pp, m_ok, w, t)
            assert e_v == pp["E"] and A_v == 0
        print(
            f"  [Adv B6] {lbl}: accepted at m={m_ok}, main={tr_ok['main_count']}=4*{SS}+4, "
            f"4 endpoints at e=E={pp['E']} verified."
        )

    # -----------------------------------------------------------------------
    # Weakened-Control (Negative) Tests for Candidate B
    # -----------------------------------------------------------------------
    print("\n  Weakened-Control (Negative) Tests (intentional proof violations):")

    # Control B-Neg1 & B-Neg2:
    # Note an interesting redundancy property of reconstruction.md: at |t| = d > D with e = E,
    # guard d gives shifted = -E AND guard d/2 gives shifted = E - 8E = -7E (also in [-8E, -E]!).
    # Verify this double-coverage directly on m1 (t1=88, d/2=44):
    assert (w1, t1) in tr1["guard_pts"][t1] and (w1, t1) in tr1["guard_pts"][t1 // 2]
    print(
        f"  [Note] Adjacent-guard overlap at |t|=d={t1}, e=E: caught by BOTH d={t1} (-E) AND d/2={t1//2} (-7E)."
    )

    # Control B-Neg1 (Omit ONE dyadic guard): construct a clean single-guard main point
    # at |t| ~ 1.3 * d, e = E on S=1 (21, 10) [Tight X=2, E=4, M=400,000], where:
    #   d:   E - 2E*(1.3)^2 = -2.38 E (CAUGHT)
    #   d/2: E - 2E*(2.6)^2 = -12.52 E < -8E (MISSED)
    #   2d:  E - 2E*(0.65)^2 = +0.155 E > -E (MISSED)
    # so omitting d causes an ACTUAL FALSE ACCEPTANCE!
    p_clean = choose_small_params_candidate_b(21, 10, X_override=2, M_floor=400_000)
    b_c, R_c, X_c, E_c = p_clean["b"], p_clean["R"], p_clean["X"], p_clean["E"]
    b2_c = b_c * b_c

    def find_clean_scales(t_target: int, e_target: int):
        K_c = R_c - t_target * t_target - b_c * X_c
        N_c = K_c * K_c - b2_c * e_target
        if N_c <= 0 or N_c > 10 ** 14:
            return []
        facs = factorize_trial(N_c)
        divs = [1]
        for pr, ex in facs:
            new_d = []
            pe = 1
            for _ in range(ex + 1):
                for dv in divs:
                    new_d.append(dv * pe)
                pe *= pr
            divs = new_d
        out = []
        for h_abs in divs:
            for sign in (1, -1):
                h_v = sign * h_abs
                u_v = N_c // h_v
                num_m = h_v + u_v - 2 * K_c
                if num_m % b2_c != 0:
                    continue
                m_c = num_m // b2_c
                if m_c % 2 != 0 or not (p_clean["M"] <= m_c < 2 * p_clean["M"]):
                    continue
                if (u_v - h_v) % (2 * b_c) != 0:
                    continue
                w_c = (u_v - h_v) // (2 * b_c)
                out.append((m_c, w_c))
        return out

    ctrl1 = None
    for d_try in p_clean["d_list"]:
        for t_try in range(int(1.25 * d_try), int(1.40 * d_try) + 1):
            for m_c, w_c in find_clean_scales(t_try, E_c):
                tr_f = run_trial_candidate_b(p_clean, m_c, enumerate_points=False)
                if tr_f["accepted"]:
                    continue
                tr_o = run_trial_candidate_b(p_clean, m_c, omit_d=d_try, enumerate_points=False)
                if tr_o["accepted"] and tr_o["main_count"] > 8:
                    ctrl1 = (d_try, t_try, m_c, w_c, tr_o)
                    break
            if ctrl1:
                break
        if ctrl1:
            break
    assert ctrl1 is not None, "Could not construct Control B-Neg1 FALSE ACCEPTANCE!"
    dc1, tc1, mc1, wc1, tro1 = ctrl1
    print(
        f"  [Control B-Neg1] Omit guard d={dc1} at t={tc1} (~{tc1/dc1:.2f}d), m={mc1} (S=1, true main=8): "
        f"ACTUAL FALSE ACCEPTANCE! accepted={tro1['accepted']}, returned S={tro1['est_S']} (main={tro1['main_count']})."
    )

    # Control B-Neg2 (Narrow guard interval to [-6E, -E-1]): on |t| = d, e = E, guard d hits -E
    # (missed by -E-1) and guard d/2 hits -7E (missed by -6E), triggering ACTUAL FALSE ACCEPTANCE!
    # Search across even D_v in [12..24] so d = D_v * 2^k gives many exact boundary candidates.
    ctrl2 = None
    for D_v in range(12, 26, 2):
        p_v = reconstruction_params(21, 10, D=D_v, M=400_000, X_override=2)
        for d_try in p_v["d_list"]:
            for m_c, w_c in find_clean_scales(d_try, E_c):
                tr_f = run_trial_candidate_b(p_v, m_c, enumerate_points=False)
                if tr_f["accepted"]:
                    continue
                tr_s = run_trial_candidate_b(
                    p_v, m_c, guard_lo_mult=-6, guard_hi_shift=-1, enumerate_points=False
                )
                if tr_s["accepted"] and tr_s["main_count"] > 8:
                    ctrl2 = (D_v, d_try, m_c, w_c, tr_s)
                    break
            if ctrl2:
                break
        if ctrl2:
            break
    assert ctrl2 is not None, "Could not construct Control B-Neg2 FALSE ACCEPTANCE!"
    Dv2, dc2, mc2, wc2, trs2 = ctrl2
    print(
        f"  [Control B-Neg2] Narrow guard interval to [-6E, -E-1] at D={Dv2}, |t|=d={dc2}, e=E, m={mc2} (S=1, true main=8): "
        f"ACTUAL FALSE ACCEPTANCE! accepted={trs2['accepted']}, returned S={trs2['est_S']} (main={trs2['main_count']})."
    )

    # Control B-Neg3: Shrink D so 8 * b^2 * E > D^4 -> exhibit ACTUAL N = 0 ZERO EXCEPTION causing 100% REJECTION!
    # Take b=9, C=4 (R=4, X=16, E=256). 8*b^2*E = 165888.
    # Choose t = C/2 + b = 2 + 9 = 11!
    # Check: A = 4 - 121 = -117 = 9 * (-13), so x = -13 is an INTEGER!
    # z = x - X = -13 - 16 = -29, h = A - b*x = 0, e = z^2 = 841, N = (A - bX)^2 - b^2*e = (-261)^2 - 81*841 = 0!
    # Now pick D_bad = 10 (even, D_bad^4 = 10000 < 165888 = 8*b^2*E) so t = 11 has d = 10:
    # At d = 10, t = 11: e - 2*E*t^2/d^2 = 841 - 512*121/100 = 841 - 619.52 = +221.48 (not in [-8E, -E] yet).
    # Try D_bad = 8: 841 - 512*121/64 = 841 - 968 = -127 (still > -256).
    # Try D_bad = 6: 841 - 512*121/36 = 841 - 1720.89 = -879.89 in [-2048, -256] = [-8E, -E]!!
    D_bad = 6
    t_zero = C // 2 + b  # 11
    A_zero = p["R"] - t_zero * t_zero
    assert A_zero % b == 0
    x_zero = A_zero // b
    z_zero = x_zero - p["X"]
    e_zero = z_zero * z_zero
    N_zero = (A_zero - b * p["X"]) ** 2 - b * b * e_zero
    assert N_zero == 0, "Expected exact N = 0!"
    shifted_zero = e_zero - Fraction(2 * E * t_zero * t_zero, D_bad * D_bad)
    assert -8 * E <= shifted_zero <= -E
    # Test 50 consecutive even scales m: EVERY SINGLE ONE must be rejected by this exact N=0 point!
    p_bad = reconstruction_params(b, C, D=D_bad, M=p["M"])
    rejected_all = 0
    for k_idx in range(50):
        m_test = p["M"] + 2 * k_idx
        tr_z = run_trial_candidate_b(p_bad, m_test, enumerate_points=False)
        if not tr_z["accepted"]:
            rejected_all += 1
        # Verify the exact N=0 point (w = z_zero + m*b//2, t_zero) lies in guard d = D_bad
        assert tr_z["guard_counts"][D_bad] >= 2  # +/- w both hit!
    assert rejected_all == 50
    print(
        f"  [Control B-Neg3] Shrink D to D_bad={D_bad} (D^4={D_bad**4} < 8b^2E={8*b*b*E}): "
        f"EXACT N=0 ZERO EXCEPTION at t={t_zero}, x={x_zero}, h=0, e={e_zero}, shifted={float(shifted_zero):.2f} "
        f"-> 50/50 (100%) scales REJECTED!"
    )
    print("  PASS: All Candidate B adversarial attacks CAUGHT; all 3 weakened controls confirmed to fail!\n")


# ===========================================================================
# SUITE B4: Full-Scale Parameter Arithmetic Verification for reconstruction.md
# ===========================================================================

def suite_b4_full_scale_arithmetic(rng: random.Random) -> None:
    print("=" * 78)
    print("SUITE B4: Full-Scale reconstruction.md Exact Arithmetic Verification")
    print("=" * 78)

    instances = [
        ("w=[1], T0=0 (S=1)", [1], 0),
        ("w=[1,2,3], T0=3 (S=2)", [1, 2, 3], 3),
        ("w=[2,4,6], T0=5 (S=0)", [2, 4, 6], 5),
        ("w=[1,3,5,7], T0=10 (S=1)", [1, 3, 5, 7], 10),
    ]

    for label, weights, target in instances:
        S_true = bruteforce_subset_sum(weights, target)
        o_res = paths_lemma_2_2_orient(weights, target, l_val=1, r_val=3)
        b, C = o_res["b"], o_res["C"]
        p = reconstruction_params(b, C, use_full_scale=True)
        R, X, E, B, D, M, Y = p["R"], p["X"], p["E"], p["B"], p["D"], p["M"], p["Y"]
        sqrt_M = B ** 512
        assert sqrt_M * sqrt_M == M
        assert Y == B * B * sqrt_M
        num_guards = len(p["d_list"])
        log2_B = B.bit_length() - 1
        assert (1 << log2_B) == B

        # Sample an actual random even m in [M, 2M)
        m = M + 2 * rng.randrange(M // 2)
        assert M <= m < 2 * M and m % 2 == 0
        H = (m * m * b * b) // 4 + m * (R - b * X)

        # 1) Verify EVERY inequality in reconstruction.md in exact integer arithmetic!
        # Positivity & shell bounds:
        assert H < (m * m * b * b) // 4
        assert H > 8 * E + 1
        assert m * D * D - 2 * E >= (m * D * D) // 2  # m - 2E/d^2 >= m/2
        # |t| <= Y for both main shell and auxiliary shells:
        assert H + E <= m * Y * Y
        assert 2 * H <= m * Y * Y  # since m - 2E/d^2 >= m/2
        # Guard coverage of D <= |t| <= Y:
        assert p["d_list"][0] == D and p["d_list"][-1] == Y
        assert num_guards == 512 * log2_B - 4 <= 512 * log2_B <= B ** 3

        # Decoding bound for |t| < D:
        # 2(|A - bX| + E/m) / b < B^6
        max_abs_K_small = b * X - R + (D - 1) ** 2
        assert 2 * (max_abs_K_small * m + E) < (B ** 6) * b * m
        # |z^2 - e| < m (since |z| < B^6 and e <= E < B^4)
        assert (B ** 12) < M and E < M
        assert (m * b) // 2 > X  # w > 0 for desired points and no w=0 point

        # No zero exception in guards: 8 * b^2 * E < D^4
        assert 8 * b * b * E < D ** 4
        # Desired points never hit guards: 2*E*(C/2)^2 / D^2 < E <=> C^2 < 2*D^2
        assert C * C < 2 * D * D

        # N <= B^10 * M^2 for |t| <= Y and e >= -8E:
        max_abs_K_Y = b * X - R + Y * Y
        N_upper = max_abs_K_Y * max_abs_K_Y + 8 * b * b * E
        assert N_upper <= (B ** 10) * M * M

        # Union bound:
        # 2*tau(N) <= 2^1025 * B^2 * M^(1/4), t choices <= 3*B^2*sqrt(M),
        # e choices <= 8*B^4, d choices <= B^3, divide by M/2
        assert 2 * Y + 1 <= 3 * B * B * sqrt_M
        assert 7 * E + 1 <= 8 * (B ** 4)
        # 2^1031 * B^11 * M^(-1/4) = 2^1031 * B^(-245) <= 2^1031 * 256^(-245) < 1/2
        # Exact check: 2 * 2^1031 < B^245
        assert (1 << 1032) < (B ** 245)

        # 2) Verify ALL 4S + 4 desired points are IN the main shell and OUTSIDE ALL guards!
        crt_Y = crt_oriented_roots(o_res["q_list"], b, C)
        half = C // 2
        desired_t = [-half] + [yv - half for yv in crt_Y] + [half]
        assert len(desired_t) == 2 * S_true + 2
        for t in desired_t:
            A_val = R - t * t
            assert A_val % b == 0
            x_val = A_val // b
            assert 0 <= x_val <= X
            z_val = x_val - X
            w_pos = z_val + (m * b) // 2
            assert w_pos > 0
            for w_s in (w_pos, -w_pos):
                e_val = w_s * w_s + m * t * t - H
                assert e_val == z_val * z_val and 0 <= e_val <= E
                # Outside EVERY guard (strictly > -E even at tightest guard d = D):
                assert e_val * D * D - 2 * E * t * t > -E * D * D

        # 3) Verify positivity & bit lengths of main query + boundary/sampled guards
        #    (and algebraic monotonicity for ALL num_guards guards!)
        assert H - 1 > 0 and H + E > H
        # Check monotonicity across all d in d_list:
        # a_g = d^2 > 0; b_g = m*d^2 - 2E increases with d (so >= m*D^2 - 2E > 0);
        # c_lo - 1 = (H - 8E)*d^2 - 1 increases with d (so >= (H - 8E)*D^2 - 1 > 0).
        assert D * D > 0
        assert m * D * D - 2 * E > 0
        assert (H - 8 * E) * D * D - 1 > 0
        assert (H - E) * D * D > (H - 8 * E) * D * D
        # Explicitly build queries at first 5, middle, and last 5 guards to check exact bit lengths
        sample_ds = p["d_list"][:3] + [p["d_list"][num_guards // 2]] + p["d_list"][-3:]
        max_q_bits = max(bit_len(m), bit_len(H + E))
        for d in sample_ds:
            d2 = d * d
            a_g = d2
            b_g = m * d2 - 2 * E
            c_lo = (H - 8 * E) * d2
            c_hi = (H - E) * d2
            assert a_g > 0 and b_g > 0 and c_lo - 1 > 0 and c_hi > c_lo
            max_q_bits = max(max_q_bits, bit_len(a_g), bit_len(b_g), bit_len(c_hi))

        print(
            f"  {label:<24} S={S_true} | bits(b)={bit_len(b):>3}, log2(B)={log2_B:>3}, "
            f"bits(M)={bit_len(M):>6}, guards={num_guards:>6}, max_q_bits={max_q_bits:>6} | ALL OK"
        )
    print("  PASS: Full-scale reconstruction.md arithmetic, positivity, and bounds verified.\n")


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(20261216)
    suite_b1_paths_lemma_2_2()
    suite_b2_small_scale_trials(rng)
    suite_b3_adversarial_and_controls()
    suite_b4_full_scale_arithmetic(rng)
    dt = time.perf_counter() - t0
    print("=" * 78)
    print(f"CANDIDATE B (reconstruction.md + paths.tex L2.2): ALL SUITES PASSED in {dt:.2f}s")
    print("=" * 78)


if __name__ == "__main__":
    main()
