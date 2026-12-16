#!/usr/bin/env python3
"""
Reproducible computational verification and edge-case stress-test suite
for the Relative Helly (`helly.tex`) and Fractional Helly (`fractional.tex`) manuscripts.

Uses only the Python 3 standard library. Deterministic seed. Read-only on inputs.
"""
import fractions
import itertools
import math
import random
import sys
from fractions import Fraction


def check_lem_iso_exhaustive():
    """Exhaustively verify Lemma `lem:iso` / `Shallow.single` over all (u, v) in F_p^d x F_p."""
    # Test convex lattice sets in d=2 for p = 5, 7 (with 2*|Y| <= p)
    cases = [
        # (d, p, convex lattice trace Y)
        (2, 5, [(0, 0), (1, 0)]),
        (2, 5, [(0, 0), (1, 0), (0, 1)]),  # |Y|=3 > p/2=2.5 (boundary check)
        (2, 7, [(0, 0), (1, 0), (0, 1)]),
        (2, 7, [(0, 0), (1, 0), (2, 0)]),  # collinear, 1D trace
        (2, 11, [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)]),
        (1, 3, [(0,)]),  # t=1, p=3
        (1, 5, [(0,), (1,)]),
    ]
    for d, p, Y in cases:
        if 2 * len(Y) > p:
            continue
        forms = list(itertools.product(range(p), repeat=d))
        total = len(forms) * p
        for x in Y:
            iso_count = 0
            for u in forms:
                vals = [sum(ui * yi for ui, yi in zip(u, y)) % p for y in Y]
                vx = sum(ui * xi for ui, xi in zip(u, x)) % p
                if vals.count(vx) == 1:
                    iso_count += 1  # unique target v = vx isolates x
            # Lemma: iso_count / total >= 1 / (2*p)  <=>  2 * iso_count >= len(forms)
            assert 2 * iso_count >= len(forms), f"Failed iso for d={d},p={p},x={x}: {iso_count}/{len(forms)}"
    return "PASS (exhaustive over F_p^d x F_p for 6 convex traces incl. t=1,p=3 and 1D)"


def check_linear_majorant():
    """Verify the linear-majorant inequality in helly.tex Verification section:
    (1+n)^a <= (1+x)^a * (1 + n/(1+x)) where x = N/p, hence
    (N+p) * q <= B * (N + p + p*n) for q <= C*(1+n)^a and B = ceil(C*(1+N/p)^a).
    """
    count = 0
    for d in [2, 3, 4, 5, 10]:
        for N in [0, 1, 2, 5, 100, 10000]:
            for p in [3, 5, 11, 101]:
                for n in [0, 1, 2, 5, 10, 100, 10000]:
                    # Raise to d+1 and cancel the positive common factors.
                    lhs = (N + p)**2 * (p * (1 + n))**(d - 1)
                    rhs = (N + p + p*n)**(d + 1)
                    assert lhs <= rhs, (d, N, p, n)
                    count += 1
    return f"PASS (exact integer arithmetic on {count} selected tuples)"



def check_outer_packing_example():
    """Verify helly.tex Section 6 eq:outerexample for d=2,3."""
    results = []
    for d, M in [(2, 2), (2, 4), (3, 2), (3, 3)]:
        r = d - 1
        ws = list(itertools.product(range(M + 1), repeat=r))
        max_y = r * M * M + 2
        count = 0
        for x in itertools.product(range(2 * M + 1), repeat=r):
            lb = max(0, max(1 + sum(wi * xi for wi, xi in zip(w, x)) - sum(wi * wi for wi in w) for w in ws))
            if lb <= max_y:
                count += (max_y - lb + 1)
        witnesses = set()
        for w in ws:
            wx = tuple(2 * wi for wi in w)
            wy = sum(wi * wi for wi in w)
            assert all(0 <= c <= 2 * M for c in wx) and 0 <= wy <= max_y
            # Violates row w by -1
            assert wy - (1 + sum(wi * xj for wi, xj in zip(w, wx)) - sum(wi * wi for wi in w)) == -1
            # Satisfies every v != w with slack ||v - w||^2 - 1 >= 0
            for v in ws:
                if v != w:
                    slack = wy - (1 + sum(vi * xj for vi, xj in zip(v, wx)) - sum(vi * vi for vi in v))
                    assert slack == sum((vi - wi) ** 2 for vi, wi in zip(v, w)) - 1 >= 0
            witnesses.add((wx, wy))
        assert len(witnesses) == len(ws)
        results.append(f"d={d},M={M}: N={count}, rows={len(ws)}")
    return "PASS (" + "; ".join(results) + ")"


def check_inner_wet_entropy_example():
    """Verify helly.tex Section 6 second example (linear interpolant of z^2) and cap disjointness."""
    results = []
    for d, M in [(2, 3), (2, 5), (3, 2), (3, 3)]:
        r = d - 1
        def g(z):
            return max((2 * j + 1) * z - j * (j + 1) for j in range(M))
        for k in range(M + 1):
            assert g(k) == k * k
        for k in range(M * 20 + 1):
            z = k / 20.0
            assert g(z) + 1e-12 >= z * z
        U = 2 * r * M * M + 2
        pts = [(x, y) for x in itertools.product(range(M + 1), repeat=r)
               for y in range(sum(xi * xi for xi in x), U + 1)]
        ws = list(itertools.product(range(M + 1), repeat=r))
        seen = set()
        for w in ws:
            cap = [(x, y) for (x, y) in pts if y - 2 * sum(wi * xi for wi, xi in zip(w, x)) + sum(wi * wi for wi in w) < 0.25]
            assert cap == [(w, sum(wi * wi for wi in w))]
            seen.update(cap)
        assert len(seen) == len(ws)
        # Weak threshold H caps
        for H in [1, 2, M * M]:
            for w in ws[:min(6, len(ws))]:
                cap = [(x, y) for (x, y) in pts if y - 2 * sum(wi * xi for wi, xi in zip(w, x)) + sum(wi * wi for wi in w) <= H]
                ub = int((2 * math.sqrt(H) + 1) ** r * (H + 1) + 1e-9)
                assert len(cap) <= ub
                for j in range(H + 1):
                    if sum(wi * wi for wi in w) + j <= U:
                        assert (w, sum(wi * wi for wi in w) + j) in cap
        results.append(f"d={d},M={M}: N={len(pts)}, bottom={len(ws)}")
    return "PASS (" + "; ".join(results) + ")"


def check_simplex_rounding_and_quadrature():
    """Verify helly.tex Section 7 simplex rounding constants, LLL cofactor bound, and eq:uniform."""
    # 1. Simplex rounding: [-1,1]^j <= K <= [-A_j, A_j]^j with A_j = 3j(j+1)
    for j in range(1, 15):
        A_j = 3 * j * (j + 1)
        # Test extreme corners of [-1,1]^j
        # lambda_i = 1/(j+1) + y_i/(j(j+1)), lambda_0 = 1/(j+1) - sum(y_i)/(j(j+1))
        min_li = Fraction(1, j + 1) - Fraction(1, j * (j + 1))
        max_li = Fraction(1, j + 1) + Fraction(1, j * (j + 1))
        min_l0 = Fraction(1, j + 1) - Fraction(j, j * (j + 1))
        max_l0 = Fraction(1, j + 1) + Fraction(j, j * (j + 1))
        assert 0 <= min_li <= max_li <= 1 and 0 <= min_l0 <= max_l0 <= 1
        # Outer bound: |lambda_i| <= 2 => |y_i| <= 2j(j+1) + j <= A_j
        assert 2 * j * (j + 1) + j <= A_j
        # LLL bound: 2^{j(j-1)/4} <= 2^{j^2}
        assert j * (j - 1) <= 4 * j * j

    # 2. Uniform quadrature on selected one-dimensional intervals and step sizes.
    for U in [1, 2, 5, 17, 100, 500]:
        for r in [1, 2, 3, 7, 25]:
            if r > U:
                continue
            grid = list(range(0, U, r))
            total_wt = r * len(grid)
            assert total_wt <= 2 * U, f"Total weight {total_wt} > 2*{U}"
            for a in range(U):
                for b in range(a, min(U, a + 40)):
                    true_cnt = b - a + 1
                    sample_wt = sum(r for g in grid if a <= g <= b)
                    err = abs(sample_wt - true_cnt)
                    if r == 1:
                        assert err == 0
                    else:
                        assert err <= r, f"1D quad err {err} > {r} for [{a},{b}]"
    return "PASS (simplex rounding j=1..14, LLL exponent comparison and 1D uniform quadrature)"


def check_bezout_height():
    """Verify pairwise Bezout elimination matrix height stays O_d(B) with no blowup."""
    rng = random.Random(123)
    for j in [2, 3, 5, 8]:
        for bits in [10, 30, 60]:
            coeffs = [rng.randint(-(2**bits), 2**bits) for _ in range(j)]
            if all(c == 0 for c in coeffs):
                coeffs[0] = 1
            # Identity matrix U
            U = [[1 if r == c else 0 for c in range(j)] for r in range(j)]
            a = list(coeffs)
            # Ensure a[0] != 0 by swapping if needed
            nz = next(i for i, v in enumerate(a) if v != 0)
            if nz != 0:
                a[0], a[nz] = a[nz], a[0]
                for r in range(j):
                    U[r][0], U[r][nz] = U[r][nz], U[r][0]
            max_step_entry = 0
            for k in range(1, j):
                if a[k] == 0:
                    continue
                x, y = a[0], a[k]
                # Extended Euclidean: p*x + q*y = g
                old_r, r_val = abs(x), abs(y)
                old_s, s_val = 1, 0
                old_t, t_val = 0, 1
                while r_val != 0:
                    quo = old_r // r_val
                    old_r, r_val = r_val, old_r - quo * r_val
                    old_s, s_val = s_val, old_s - quo * s_val
                    old_t, t_val = t_val, old_t - quo * t_val
                g = old_r
                p = old_s if x >= 0 else -old_s
                q = old_t if y >= 0 else -old_t
                assert p * x + q * y == g
                m00, m01 = p, -y // g
                m10, m11 = q, x // g
                assert m00 * m11 - m01 * m10 == 1
                max_step_entry = max(max_step_entry, abs(m00), abs(m01), abs(m10), abs(m11))
                # Right-multiply U columns (0, k) by [[m00, m01], [m10, m11]]
                for row in range(j):
                    u0, uk = U[row][0], U[row][k]
                    U[row][0] = u0 * m00 + uk * m10
                    U[row][k] = u0 * m01 + uk * m11
                a[0], a[k] = g, 0
            # Verify original coeffs * U == (g, 0, ..., 0)
            prod = [sum(coeffs[r] * U[r][c] for r in range(j)) for c in range(j)]
            assert prod[0] == math.gcd(*coeffs) and all(v == 0 for v in prod[1:])
            max_u_bits = max(abs(U[r][c]).bit_length() for r in range(j) for c in range(j))
            assert max_u_bits <= j * (bits + 3)
    return "PASS (Bezout elimination and bit-height checks for j in {2,3,5,8} and bit budgets in {10,30,60})"


def check_d1_cases():
    """Verify d=1 unequal-weight discrete shift AND open-interval subtlety."""
    rng = random.Random(7)
    # 1. Unequal positive weights on finite linearly ordered support
    for _ in range(1000):
        m = rng.randint(2, 12)
        w = [rng.uniform(0.1, 5.0) for _ in range(m)]
        T = rng.uniform(0.05, sum(w) * 0.8)
        a1, b1 = sorted([rng.randint(0, m - 1), rng.randint(0, m - 1)])
        a2, b2 = sorted([rng.randint(0, m - 1), rng.randint(0, m - 1)])
        def shift_set(a, b):
            return {i for i in range(a, b + 1) if sum(w[i : b + 1]) >= T}
        f1, f2 = shift_set(a1, b1), shift_set(a2, b2)
        inter_mass = sum(w[max(a1, a2) : min(b1, b2) + 1]) if max(a1, a2) <= min(b1, b2) else 0.0
        assert (inter_mass >= T - 1e-12) == bool(f1 & f2) or abs(inter_mass - T) < 1e-11
        if f1 & f2:
            # Verify larger left endpoint lies in both
            L1, L2 = min(f1), min(f2)
            assert max(L1, L2) in f1 and max(L1, L2) in f2

    # 2. Open-interval subtlety in continuous R^1: I1 = (0, 2), I2 = (-1, 1), T = 1
    # Closed translate [0, 1]: valid x in I1 is (0, 1), valid x in I2 is (-1, 0) -> DISJOINT!
    # Open translate (0, 1): valid x in I1 is [0, 1], valid x in I2 is [-1, 0] -> intersects at {0}!
    I1, I2, T = (0.0, 2.0), (-1.0, 1.0), 1.0
    assert min(I1[1], I2[1]) - max(I1[0], I2[0]) == T  # good pair!
    # Closed translate shift intervals are open: (0, 1) and (-1, 0) -> empty intersection
    closed_overlap_exists = max(I1[0], I2[0]) < min(I1[1] - T, I2[1] - T)
    assert not closed_overlap_exists
    # Open translate shift intervals are closed: [0, 1] and [-1, 0] -> intersection {0}
    open_overlap_exists = max(I1[0], I2[0]) <= min(I1[1] - T, I2[1] - T)
    assert open_overlap_exists
    return "PASS (1000 unequal-weight d=1 trials + open-interval (0,T) vs [0,T] subtlety confirmed)"


def check_lem_direction_and_potential():
    """Verify lem:direction cone net arithmetic and fractional v1 potential inequalities."""
    for d in range(2, 51):
        eta = Fraction(1, 4 * d * d * (d + 1))
        lost = Fraction(d * (d - 1), 2) * eta
        rem = Fraction(1, d + 1) - lost
        assert rem > Fraction(7, 8 * (d + 1))
    for L in [2, 3, 5, 10, 100]:
        assert (1 - 1 / L) ** L >= 0.25 - 1e-12
        for v_int in range(1, 100):
            v = v_int / 100.0
            assert 1 - (1 - v) ** (1 - 1 / L) >= (1 - 1 / L) * v - 1e-12
    return "PASS (lem:direction d=2..50 & potential concavity/product bounds)"


def check_prescribed_k_and_even_sum():
    """Verify fractional.tex v2 Section 8.1 prescribed-k and even-sum lower bounds."""
    # 1. Even-sum lattice example (v2 lines 889-903)
    for d in [2, 3, 4, 5]:
        assert d + 1 < 2 * d
        e1 = [1] + [0] * (d - 1)
        assert sum(e1) % 2 == 1
        ineqs = [(i, s, e1[i]) for i in range(d) for s in (+1, -1)]
        for k in [1, 2, 5]:
            for omit, (c, s, v) in enumerate(ineqs):
                pts = set()
                for t in range(k):
                    y = list(e1)
                    y[c] = v - s * (2 * t + 1)
                    assert sum(y) % 2 == 0
                    for j, (c2, s2, v2) in enumerate(ineqs):
                        if j != omit:
                            assert (y[c2] >= v2) if s2 == +1 else (y[c2] <= v2)
                    pts.add(tuple(y))
                assert len(pts) == k

    # 2. Prescribed-k paraboloid lower bound (v2 lines 842-887)
    checked = 0
    for d in [2, 3, 4]:
        r, D = d - 1, d + 1
        c_d = 1.0 / (64.0 * r)
        for k, eps in [(10**20, 0.0), (10**20, 1e-8), (10**24, 1e-10)]:
            bound = k ** (1.0 / (r + 2)) if eps == 0 else min(k ** (1.0 / (r + 2)), eps ** (-0.5))
            M = math.floor(c_d * bound)
            if M < 20:
                continue
            m = M ** r
            L = k // (4 * r * (M ** (r + 2)))
            v = L // 8
            u = m // (2 * D)
            assert L >= 100 and v >= 16 and u >= 1
            assert m * v >= 8 * (eps * k + m)
            assert m * (r * L * M * M + v + 1) < k
            assert D * u + (eps * k + m) / v <= 5 * m / 8
            assert math.sqrt(v / L) < 0.5
            checked += 1
    assert checked >= 8
    return f"PASS (even-sum d=2..5, k=1,2,5 & {checked} prescribed-k paraboloid regimes)"


def check_mixed_measure_convergence():
    """Verify Riemann-sum convergence for mixed measure Z x R on 2D unit disk minus caps."""
    # Unit disk in R^2 has area pi; dilate x1 by l, x2 by 1/l -> Z x R mixed mass = (1/l) sum_{z in Z} length(disk_{z/l})
    def disk_mixed_mass(l):
        total = 0.0
        for z in range(-l, l + 1):
            u = z / l
            if abs(u) < 1.0:
                total += (2.0 * math.sqrt(1.0 - u * u)) / l
        return total
    errs = [abs(disk_mixed_mass(l) - math.pi) for l in [10, 100, 1000, 5000]]
    assert errs[-1] < 1e-4 and errs[0] > errs[-1]
    return f"PASS (mixed ZxR disk convergence errors: {', '.join(f'{e:.2e}' for e in errs)})"


def check_lean_growth_mismatch():
    """Check a counterexample to the earlier rounding rule for nonintegral theta*T,
    and verify the repaired bound F*(T-1) < gains."""
    F = 10
    theta_T = Fraction(101, 100)
    # New leaves S_0,...,S_9: one of size 2, nine of size 1, all outside U(K)
    leaf_sizes = [2] + [1] * 9
    gains = sum(leaf_sizes)  # 11
    assert gains > F * theta_T  # lem:growth hypothesis: 11 > 10.1 holds!
    heavy_prose = [j for j, sz in enumerate(leaf_sizes) if sz >= theta_T]
    assert heavy_prose == [0]
    # To match heavy_prose with T_lean : Nat (sz >= T_lean), T_lean MUST be ceil(theta_T) = 2:
    T_lean = math.ceil(theta_T)
    assert [j for j, sz in enumerate(leaf_sizes) if sz >= T_lean] == heavy_prose
    # Original upstream Lean hypothesis F * T_lean < gains FAILS:
    assert not (F * T_lean < gains), "Expected upstream F*T < gains to fail!"
    # Repaired Lean hypothesis F * (T_lean - 1) < gains SUCCEEDS for EVERY real theta_T > 0:
    assert F * (T_lean - 1) < gains
    # Check algebraically: for all real x > 0, ceil(x) - 1 < x
    for x in [0.001, 0.5, 1.0, 1.01, 2.0, 3.7, 100.0]:
        assert math.ceil(x) - 1 < x
    return "PASS (counterexample confirmed: gains=11 > F*thetaT=10.1, T_lean=2 fails 20<11, repair 10<11 holds)"


def main():
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    tests = [
        ("lem:iso exhaustive", check_lem_iso_exhaustive),
        ("linear majorant", check_linear_majorant),
        ("helly outer packing example", check_outer_packing_example),
        ("helly inner/wet/entropy example", check_inner_wet_entropy_example),
        ("simplex rounding & quadrature", check_simplex_rounding_and_quadrature),
        ("Bezout height stability", check_bezout_height),
        ("d=1 discrete & open-interval", check_d1_cases),
        ("lem:direction & potential", check_lem_direction_and_potential),
        ("prescribed-k & even-sum lower bounds", check_prescribed_k_and_even_sum),
        ("mixed-measure convergence", check_mixed_measure_convergence),
        ("Shallow.Branch.growth threshold regression", check_lean_growth_mismatch),
    ]
    for name, fn in tests:
        res = fn()
        print(f"[OK] {name}: {res}")
    print(f"\nAll {len(tests)} verification checks passed.")


if __name__ == "__main__":
    main()
