#!/usr/bin/env python3
"""Standalone deterministic exact-arithmetic verification suite for
"Integer quadratic programming with few constraints: A fixed matching
objective and a reduction to a box" (paper/quadratic.tex).

Uses only the Python 3 standard library and exact arbitrary-precision
integer/rational arithmetic (zero floating-point operations, zero wall-clock
timestamps in output for 100% byte-reproducible logs).

Usage:
    python3 -I -B checks/verify_quadratic.py          # default suite (~12s)
    python3 -I -B checks/verify_quadratic.py --large  # also runs 3M/4.3M-bit k=3 checks
"""
import argparse
from fractions import Fraction
from itertools import combinations, product
from math import ceil, factorial, gcd, lcm, prod


def next_pow(base: int, lower_strict: int) -> int:
    """Least power of `base` strictly exceeding `lower_strict`."""
    p = 1
    while p <= lower_strict:
        p *= base
    return p


def next_pow_ge(base: int, lower: int) -> int:
    """Least power of `base` >= `lower`."""
    p = 1
    while p < lower:
        p *= base
    return p


# ============================================================================
# 1. Section 2.1: 2D continued-fraction lattice and eq:lines / eq:away
# ============================================================================
def cf_tables(qs):
    l = len(qs)
    b = [0] * (l + 2)
    b[l] = 1
    b[l + 1] = 1
    for j in range(l - 1, -1, -1):
        b[j] = qs[j] * b[j + 1] + b[j + 2]
    # U_{-1} = 0, U_0 = 1, U_{j+1} = q_j U_j + U_{j-1}; store U[j+1] = U_j.
    U = [0] * (l + 2)
    U[0] = 0
    U[1] = 1
    for j in range(l):
        U[j + 2] = qs[j] * U[j + 1] + U[j]
    return b, U


def verify_sec21():
    tested_seqs = 0
    tested_pts = 0
    edge_cases = [
        (1,), (2,), (1, 1), (1, 100), (100, 1), (1, 1, 1, 1),
        (5, 1, 10, 1), (2, 7, 1, 3, 2), (1, 2, 3, 4, 5),
    ]
    seqs = list(edge_cases)
    for l in range(1, 5):
        for qs in product((1, 2, 4), repeat=l):
            seqs.append(qs)

    min_ratio_away = Fraction(10**9, 1)
    for qs in seqs:
        l = len(qs)
        b, U = cf_tables(qs)
        B, a = b[0], b[1]
        assert gcd(B, a) == 1
        ws = [((-1) ** j * b[j + 1], U[j + 1]) for j in range(-1, l)]
        assert ws[0] == (-B, 0)
        assert ws[1] == (a, 1)
        for j in range(0, l - 1):
            wj = ws[j + 1]
            wjm1 = ws[j]
            wjp1 = ws[j + 2]
            assert wjp1 == (qs[j] * wj[0] + wjm1[0], qs[j] * wj[1] + wjm1[1])
        for j in range(0, l):
            wjm1 = ws[j]
            wj = ws[j + 1]
            det = wjm1[0] * wj[1] - wjm1[1] * wj[0]
            assert det == ((-1) ** (j - 1)) * B
            assert B == U[j + 1] * b[j] + U[j] * b[j + 1]
            prod_j = b[j + 1] * U[j + 1]
            assert qs[j] * prod_j <= B <= (qs[j] + 2) * prod_j
            assert (wj[0] - a * wj[1]) % B == 0

        slopes = [Fraction(b[j + 1], U[j + 1]) for j in range(l)]
        assert all(slopes[j] > slopes[j + 1] for j in range(l - 1))

        if B <= 2000:
            line_vecs = ws[1:]
            for y in range(-B, B + 1):
                if y == 0:
                    continue
                x0 = (a * y) % B
                for t in range(-2, 3):
                    x = x0 + t * B
                    if x == 0:
                        continue
                    tested_pts += 1
                    hits = [j for j, (wx, wy) in enumerate(line_vecs) if x * wy == y * wx]
                    assert len(hits) <= 1
                    if not hits:
                        assert 4 * abs(x * y) >= B
                        r = Fraction(abs(x * y), B)
                        if r < min_ratio_away:
                            min_ratio_away = r
                    else:
                        j = hits[0]
                        wx, wy = line_vecs[j]
                        assert y % wy == 0 and x == (y // wy) * wx
        tested_seqs += 1

    print(
        f"[PASS] Sec 2.1 (2D CF lattice & eq:away): {tested_seqs} sequences, "
        f"{tested_pts:,} nonzero lattice points; min |xy|/b off lines = {min_ratio_away} (>= 1/4)"
    )


# ============================================================================
# 2. Polynomial arithmetic over Z[S] and exact Bareiss Sylvester resultant
# ============================================================================
def poly_add(p, q):
    m = max(len(p), len(q))
    r = [0] * m
    for i, v in enumerate(p):
        r[i] += v
    for i, v in enumerate(q):
        r[i] += v
    while len(r) > 1 and r[-1] == 0:
        r.pop()
    return r


def poly_scale(p, c):
    if c == 0:
        return [0]
    return [c * v for v in p]


def poly_mul_S(p, c):
    if c == 0:
        return [0]
    return [0] + [c * v for v in p]


def poly_eval(p, x):
    acc = 0
    for v in reversed(p):
        acc = acc * x + v
    return acc


def sylvester_resultant_abs(f, g):
    """Exact |Res(f, g)| for f, g in Z[S] (ascending powers) via Bareiss elimination."""
    df, dg = len(f) - 1, len(g) - 1
    assert f[-1] != 0 and g[-1] != 0
    N = df + dg
    fd = list(reversed(f))
    gd = list(reversed(g))
    M = []
    for i in range(dg):
        M.append([0] * i + fd + [0] * (dg - 1 - i))
    for i in range(df):
        M.append([0] * i + gd + [0] * (df - 1 - i))
    prev = 1
    for k in range(N - 1):
        piv = None
        for r in range(k, N):
            if M[r][k] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != k:
            M[k], M[piv] = M[piv], M[k]
        pk = M[k][k]
        for r in range(k + 1, N):
            mrk = M[r][k]
            for c in range(k + 1, N):
                q, rem = divmod(pk * M[r][c] - mrk * M[k][c], prev)
                assert rem == 0
                M[r][c] = q
            M[r][k] = 0
        prev = pk
    return abs(M[N - 1][N - 1])


# ============================================================================
# 3. Full construction: Sec 2.2-2.4 (lem:balance, lem:main, th:main),
#    Sec 3 (eq:product), Sec 4.1 (LCM simplex), Sec 4.3(1,3), Sec 5 (Ready)
# ============================================================================
def build_instance(n, k, edges, R=4, delta=Fraction(1, 1), integral_W=True):
    assert 2 <= k <= n and R >= 4 and 0 < delta <= 1
    edge_set = {tuple(sorted(e)) for e in edges}

    # Section 2.2: graph arithmetic
    L = 10**4 * (k**4) * n * R
    kn_fact = factorial(k * n)
    P = {}
    idx = 0
    for i in range(k):
        for u in range(n):
            idx += 1
            P[(i, u)] = 1 + (L + idx) * kn_fact
    P_vals = list(P.values())
    assert all(gcd(x, y) == 1 for x, y in combinations(P_vals, 2))
    assert min(P_vals) > L
    assert Fraction(max(P_vals), min(P_vals)) <= 1 + Fraction(1, 10**4 * k**3)
    Q = prod(P_vals)

    def compat(i, u, j, v):
        if i == j:
            return u == v
        if i < j:
            return u < v and (u, v) in edge_set
        return v < u and (v, u) in edge_set

    m = {}
    for i in range(k):
        for u in range(n):
            m[(i, u)] = prod(
                P[(j, v)] for j in range(k) for v in range(n) if compat(i, u, j, v)
            )

    # Section 2.3: prescribing short lines and balancing denominators
    q0 = next_pow_ge(2, ceil(100 / delta))
    F = 8 * k * R * (4 * Q * Q) ** k
    M = next_pow(3, 100 * q0 * F * Q * Q)
    Z = M ** (k - 1)
    assert gcd(q0, Z) == 1
    d = [M**i for i in range(k - 1)]
    d.append(-sum(d))
    assert sum(d) == 0
    assert all(Fraction(abs(di), Z) <= Fraction(2, M) for di in d)
    assert all(Z // gcd(abs(di), Z) >= M for di in d)

    q0_inv = pow(q0, -1, Z)
    c_list = []
    alpha_list = []
    last_res_class = []
    lambdas = []
    U_prev_pair = []

    for i in range(k):
        cs = []
        alphas = []
        f_prev = 1
        for u in range(n):
            f_cur = Q // m[(i, u)]
            assert Q % m[(i, u)] == 0
            cls = ((f_cur - f_prev) * q0_inv) % Z
            if u < n - 1:
                c_val = cls if cls > 0 else Z
                cs.append(c_val)
            else:
                last_res_class.append(cls)
                cs.append(None)
            assert Q % P[(i, u)] == 0
            alphas.append(((Q // P[(i, u)]) ** (2 * k)) * (m[(i, u)] ** 2))
            f_prev = f_cur
        U_jm1 = [0]
        U_j = [1]
        U_jm1, U_j = U_j, poly_add(poly_scale(U_j, q0), U_jm1)
        for u in range(n - 1):
            U_jm1, U_j = U_j, poly_add(poly_scale(U_j, cs[u]), U_jm1)
            U_jm1, U_j = U_j, poly_add(poly_mul_S(U_j, alphas[u]), U_jm1)
        assert len(U_j) - 1 == n - 1
        assert len(U_jm1) - 1 == n - 2
        lambdas.append(alphas[n - 1] * U_j[-1])
        c_list.append(cs)
        alpha_list.append(alphas)
        U_prev_pair.append((U_jm1, U_j))

    V = 10**4 * k * Z * max(lambdas)
    U_2n_list = []
    U_2np1_list = []
    for i in range(k):
        lam_i = lambdas[i]
        cls = last_res_class[i]
        low = (V + lam_i - 1) // lam_i
        rem = (cls - low) % Z
        c_in = low + rem
        assert c_in > 0 and c_in % Z == cls
        assert V <= c_in * lam_i and 10**4 * k * (c_in * lam_i - V) < V
        c_list[i][n - 1] = c_in
        U_2nm2, U_2nm1 = U_prev_pair[i]
        U_2n = poly_add(poly_scale(U_2nm1, c_in), U_2nm2)
        U_2np1 = poly_add(poly_mul_S(U_2n, alpha_list[i][n - 1]), U_2nm1)
        assert len(U_2np1) - 1 == n and U_2np1[-1] == c_in * lam_i
        assert U_2np1[0] == q0
        assert U_2n[0] == 1 + q0 * sum(c_list[i])
        assert all(x >= 0 for x in U_2n) and all(x >= 0 for x in U_2np1)
        U_2n_list.append(U_2n)
        U_2np1_list.append(U_2np1)

    K_trials = k * (n + 2)
    D = 6 * factorial(K_trials)
    c_sums = [sum(cs) for cs in c_list]
    t0 = 10**4 * k * (K_trials + 1 + max(c_sums))

    chosen_t = []
    c_star = []
    b_polys = []
    pair_res = []
    for i in range(k):
        found = False
        for t in range(t0 + 1, t0 + K_trials + 1):
            if t in chosen_t:
                continue
            cs_val = D * t - 1 - c_sums[i]
            assert cs_val > 0
            bp = poly_add(poly_scale(U_2np1_list[i], cs_val + 1), U_2n_list[i])
            assert len(bp) - 1 == n
            assert bp[0] == 1 + q0 * D * t
            assert 1000 * k * abs(bp[-1] - D * V * t0) < D * V * t0
            rs = [sylvester_resultant_abs(bp, prev) for prev in b_polys]
            if all(r > 0 for r in rs):
                chosen_t.append(t)
                c_star.append(cs_val)
                b_polys.append(bp)
                pair_res.extend(rs)
                found = True
                break
        assert found

    E = 1 + Z + sum(poly_eval(bp, 1) + cs_val for bp, cs_val in zip(b_polys, c_star))
    step = 2 * Z * prod(pair_res) * (Q ** (2 * k) if integral_W else 1)
    S0 = step * ((10**4 * k * F * E) // step + 1)
    assert S0 > 10**4 * k * F * E
    assert S0 % 6 == 0 and S0 % (2 * Z) == 0
    H = S0 * (Q ** (2 * k))
    wn = D * V * t0 * (S0 ** (n - 1))
    wd = Q ** (2 * k)
    assert wn > wd
    if integral_W:
        assert wn % wd == 0
        W_int = wn // wd
    else:
        W_int = None

    local_b = []
    local_U = []
    moduli = []
    for i in range(k):
        qs = [q0]
        for u in range(n):
            qs.append(c_list[i][u])
            qs.append(alpha_list[i][u] * S0)
        qs.append(c_star[i])
        assert len(qs) == 2 * n + 2
        b_tab, U_tab = cf_tables(qs)
        assert b_tab[0] == poly_eval(b_polys[i], S0)
        assert b_tab[0] % 6 == 1
        assert 500 * k * abs(b_tab[0] * wd - H * wn) < H * wn
        for u in range(n):
            assert U_tab[2 * (u + 1) + 1] % Z == (Q // m[(i, u)]) % Z
            assert U_tab[2 * (u + 1) + 2] % Z == q0 % Z
        local_b.append(b_tab)
        local_U.append(U_tab)
        moduli.append(b_tab[0])

    for i in range(k):
        assert gcd(moduli[i], 6) == 1 and gcd(moduli[i], Z) == 1
        for j in range(i + 1, k):
            assert gcd(moduli[i], moduli[j]) == 1

    # Section 5: check ALL 15 Lean Conic.Ready fields when W is integral
    ready_checked = False
    if integral_W:
        L0 = min(P_vals) - 1
        V0 = max(P_vals)
        C_lean = 4 * k * R * Q
        budget = 2 * k * W_int
        upper = R * budget
        assert 1 <= L0
        assert all(L0 < pv <= V0 for pv in P_vals)
        assert 2 * C_lean * Q < M
        assert 4 * R * k < L0 * L0
        for i in range(k):
            assert 4 * upper < moduli[i]
            for j in range(2 * n + 2):
                price_j = local_b[i][j + 1] * local_U[i][j + 1]
                if j == 0 or j % 2 == 1:
                    assert upper < price_j
                else:
                    u = j // 2 - 1
                    assert upper < (C_lean**2) * price_j
                    amt = price_j * (m[(i, u)] ** 2)
                    assert 3 * W_int * (V0 ** (2 * k)) <= 4 * amt
                    assert 2 * amt <= 3 * W_int * (L0 ** (2 * k))
        ready_checked = True

    # Section 2.4: weights N, A_i, B_i
    prod_mod = prod(moduli)
    N = Z * prod_mod
    cof_mod = [Z * prod(moduli[j] for j in range(k) if j != i) for i in range(k)]
    for i in range(k):
        assert cof_mod[i] * moduli[i] == N
    A = [N + 2 * cof_mod[i] for i in range(k)]
    B = [N + 2 * d[i] * prod_mod - 2 * local_b[i][1] * cof_mod[i] for i in range(k)]
    weights = [N] + [x for pair in zip(A, B) for x in pair]
    assert all(w % 2 == 1 for w in weights)
    assert len(set(weights)) == 2 * k + 1
    d_num, d_den = delta.numerator, delta.denominator
    red_nums = []
    for i in range(k):
        assert B[i] < N < A[i]
        assert 20 * d_den * abs(A[i] - N) < d_num * N
        assert 20 * d_den * abs(B[i] - N) < d_num * N
        red_num_A = moduli[i] + 2
        assert red_num_A * cof_mod[i] == A[i]
        assert gcd(red_num_A, moduli[i]) == 1
        gd = gcd(abs(d[i]), Z)
        Zi = Z // gd
        di_red = d[i] // gd
        expected_den_B = moduli[i] * Zi
        expected_g_B = gd * prod(moduli[j] for j in range(k) if j != i)
        assert expected_g_B * expected_den_B == N
        red_num_B = expected_den_B + 2 * di_red * moduli[i] - 2 * local_b[i][1] * Zi
        assert red_num_B * expected_g_B == B[i]
        assert gcd(red_num_B, expected_den_B) == 1
        assert 2 * red_num_B > M * moduli[i]
        red_nums.append(red_num_B)
    if k == 2:
        assert gcd(*weights) == 1
    else:
        assert d[0] == 1 and all(gcd(moduli[i], Z) == 1 for i in range(k))

    # Theorem 1 (both families), Sec 3 (eq:product), Sec 4.1 (LCM simplex), Sec 4.3(1,3)
    T = (2 * k * wn) // wd
    U_th1 = 4 * k * N
    z_nonempty = U_th1 - sum(A[i] + B[i] for i in range(k))
    assert z_nonempty > 0
    assert sum((A[i] + B[i]) * N for i in range(k)) + N * z_nonempty == N * U_th1

    assert d_den * max(weights) < (d_den + d_num) * min(weights)
    if k == 2:
        NU_lcm = lcm(*weights)
        assert NU_lcm % N == 0
        U_lcm = NU_lcm // N
        assert all(NU_lcm % w == 0 for w in weights)
        assert all(U_lcm % rn == 0 for rn in red_nums)
    else:
        U_lcm = max(red_nums)
    lhs_a1 = sum(A[i] * local_b[i][1] + B[i] for i in range(k))
    q_a1 = sum(local_b[i][1] + 1 for i in range(k))
    assert q_a1 * N == lhs_a1
    assert 0 < q_a1 < min(U_th1, U_lcm)

    M_box = 1 + (2 * k * R * wn + wd - 1) // wd
    assert M_box * M_box * wd > 2 * k * R * wn >= R * T * wd

    wn_k = wn**k
    wd_k = wd**k
    T_prod = (2 * wn_k) // wd_k
    found_cliques = 0
    tuples_checked = 0
    for tup in product(range(n), repeat=k):
        tuples_checked += 1
        is_clq = all(
            tup[i] < tup[j] and (tup[i], tup[j]) in edge_set
            for i in range(k)
            for j in range(i + 1, k)
        )
        ms = [m[(i, tup[i])] for i in range(k)]
        Ps = [P[(i, tup[i])] for i in range(k)]
        g_val = gcd(*ms)
        J_val = prod(Ps)
        assert (g_val == J_val) == is_clq
        if not is_clq:
            assert J_val > L * g_val
        xs, ys = [], []
        for i in range(k):
            ri = ms[i] // g_val
            pos = 2 * (tup[i] + 1)
            xi = ri * local_b[i][pos + 1]
            yi = ri * local_U[i][pos + 1]
            assert 0 < xi < N and 0 < yi < N
            assert 0 < xi <= Q * moduli[i] and 0 < yi <= Q * moduli[i]
            xs.append(xi)
            ys.append(yi)
            if is_clq:
                assert 20 * k * abs(xi * yi * wd - wn) < wn
        lin = sum(A[i] * xs[i] + B[i] * ys[i] for i in range(k))
        loc_qs = []
        for i in range(k):
            q_loc, rem_loc = divmod(xs[i] - local_b[i][1] * ys[i], moduli[i])
            assert rem_loc == 0
            loc_qs.append(q_loc)
        q_glob, rem_glob = divmod(sum(d[i] * ys[i] for i in range(k)), Z)
        assert rem_glob == 0
        q_lin = sum(xs[i] + ys[i] + 2 * loc_qs[i] for i in range(k)) + 2 * q_glob
        assert q_lin * N == lin
        assert 0 < q_lin < min(U_th1, U_lcm)
        cost = sum(xs[i] * ys[i] for i in range(k))
        # Sec 4.3(1): diagonal quadratic identity 2F = sum((x_i + y_i)^2 - x_i^2 - y_i^2)
        diag_val = sum((xs[i] + ys[i]) ** 2 - xs[i] ** 2 - ys[i] ** 2 for i in range(k))
        assert diag_val == 2 * cost
        prod_xy = prod(xs[i] * ys[i] for i in range(k))
        if is_clq:
            found_cliques += 1
            assert cost <= T
            assert prod_xy <= T_prod
            # Sec 4.3(3): orthant linear-slack extension s = T + 1 - cost >= 1
            s_slack = T + 1 - cost
            assert s_slack >= 1
            assert cost + (M_box * (lin - N * q_lin)) ** 2 + s_slack == T + 1
            for r_mult in (-3, -2, 2, 3):
                assert (r_mult**2) * cost > T
                assert (abs(r_mult) ** (2 * k)) * prod_xy > T_prod
        else:
            assert cost * wd > 2 * k * R * wn >= R * T * wd
            assert prod_xy * wd_k > 2 * R * wn_k >= R * T_prod * wd_k
            assert all(xs[i] * ys[i] * wd > 2 * R * wn for i in range(k))

    expected_cliques = sum(
        1
        for comb in combinations(range(n), k)
        if all((u, v) in edge_set for u, v in combinations(comb, 2))
    )
    assert found_cliques == expected_cliques

    return {
        "n": n, "k": k, "R": R, "delta": delta, "integral_W": integral_W,
        "ready_checked": ready_checked,
        "N": N, "A": A, "B": B, "wn": wn, "wd": wd, "T": T,
        "U_th1": U_th1, "U_lcm": U_lcm, "moduli": moduli, "local_b": local_b,
        "cliques": found_cliques, "tuples_checked": tuples_checked,
        "N_bits": N.bit_length(),
    }


def verify_full_constructions(run_large: bool = False):
    cases = [
        (2, 2, [], 4, Fraction(1, 1), True),
        (2, 2, [(0, 1)], 4, Fraction(1, 1), False),
        (2, 2, [(0, 1)], 17, Fraction(1, 4), True),
        (3, 2, [], 4, Fraction(1, 1), True),
        (3, 2, [(0, 2)], 9, Fraction(1, 2), False),
        (3, 2, [(0, 1), (1, 2)], 5, Fraction(1, 1), True),
        (3, 2, [(0, 1), (0, 2), (1, 2)], 4, Fraction(1, 8), True),
    ]
    if run_large:
        cases.extend([
            (3, 3, [(0, 1), (1, 2)], 4, Fraction(1, 1), True),
            (3, 3, [(0, 1), (0, 2), (1, 2)], 4, Fraction(1, 1), False),
        ])
    results = []
    ready_count = 0
    total_tuples = 0
    for args in cases:
        res = build_instance(*args)
        results.append(res)
        if res["ready_checked"]:
            ready_count += 1
        total_tuples += res["tuples_checked"]
        mode = "int-W/Ready" if res["ready_checked"] else "rat-W"
        print(
            f"  [OK] (n={res['n']}, k={res['k']}, R={res['R']}, delta={res['delta']}, {mode}): "
            f"cliques={res['cliques']}, tuples={res['tuples_checked']}, N_bits={res['N_bits']:,}"
        )
    print(
        f"[PASS] Sec 2.2-2.4, 3, 4.1, 4.3(1,3), 5(Ready): {len(results)} full instances "
        f"({ready_count} with all 15 Lean Ready fields, {total_tuples} label tuples) verified"
    )
    return results


# ============================================================================
# 4. Section 4.2: prop:pairs (pairwise coprimality, duplication, signed < N')
# ============================================================================
def odd_part(x: int) -> int:
    assert x != 0
    x = abs(x)
    return x // (x & -x)


def duplicate_from_paper(a_list, N, H0, delta=Fraction(1, 1), signed=False, check_gcd=True):
    m_len = len(a_list)
    k = m_len // 2
    B = next_pow(2, 4 * H0)
    ts = [B**j for j in range(1, m_len + 1)]
    polys = [(N, 0)]
    for aj, tj in zip(a_list, ts):
        if not signed:
            polys.append((N, -2 * tj))
            polys.append((2 * aj - N, 2 * tj))
        else:
            ej = 2 * (aj - N)
            assert ej != 0
            polys.append((N + min(ej, 0), -2 * tj))
            polys.append((N - max(ej, 0), -2 * tj))
    step = 1
    for (r1, s1), (r2, s2) in combinations(polys, 2):
        det = abs(r1 * s2 - r2 * s1)
        assert det > 0
        step *= odd_part(det)
    assert step % 2 == 1
    d_num, d_den = delta.numerator, delta.denominator
    bound = (100 * k * H0 * (1 + sum(ts)) * d_den + d_num - 1) // d_num
    q_mult = bound // step + 1
    if q_mult % 2 == 0:
        q_mult += 1
    C0 = step * q_mult
    assert C0 % 2 == 1 and C0 > bound
    vals = [r * C0 + s for r, s in polys]
    Np = vals[0]
    ap = vals[1:]
    assert Np == C0 * N
    assert all(w > 0 and w % 2 == 1 for w in vals)
    if check_gcd:
        assert all(gcd(x, y) == 1 for x, y in combinations(vals, 2))
    assert all(8 * d_den * abs(w - Np) < d_num * Np for w in ap)
    assert d_den * max(vals) < (d_den + d_num) * min(vals)
    if signed:
        assert all(w < Np for w in ap)
    return Np, ap


def verify_sec42(inst_small):
    box_vecs = 0
    for a_list, N, H0, delta in [
        ([99, 103], 101, 5, Fraction(1, 1)),
        ([99, 101, 105, 107], 103, 2, Fraction(1, 1)),
        ([999, 1003], 1001, 4, Fraction(1, 4)),
    ]:
        for signed in (False, True):
            Np, ap = duplicate_from_paper(a_list, N, H0, delta, signed=signed)
            for v in product(range(-H0, H0 + 1), repeat=len(ap)):
                box_vecs += 1
                cong_new = sum(w * x for w, x in zip(ap, v)) % Np == 0
                if not signed:
                    dup_ok = all(v[2 * j] == v[2 * j + 1] for j in range(len(a_list)))
                else:
                    dup_ok = all(v[2 * j] == -v[2 * j + 1] for j in range(len(a_list)))
                cong_old = sum(a_list[j] * v[2 * j] for j in range(len(a_list))) % N == 0
                assert cong_new == (dup_ok and cong_old)
                if cong_new and all(x > 0 for x in v) and not signed:
                    U_cap = prod(ap)
                    q_val, rem = divmod(sum(w * x for w, x in zip(ap, v)), Np)
                    assert rem == 0 and 0 < q_val < U_cap

    a_real = [x for pair in zip(inst_small["A"], inst_small["B"]) for x in pair]
    N_real = inst_small["N"]
    W_ceil = (inst_small["wn"] + inst_small["wd"] - 1) // inst_small["wd"]
    k_real = inst_small["k"]
    R_real = inst_small["R"]
    H0_real = 10 * k_real * R_real * ((1 + W_ceil) ** (2 * k_real)) + 2 * N_real + 1
    Np_real, ap_real = duplicate_from_paper(
        a_real, N_real, H0_real, Fraction(1, 1), signed=False, check_gcd=False
    )
    Np_sig, _ = duplicate_from_paper(
        a_real, N_real, H0_real, Fraction(1, 1), signed=True, check_gcd=False
    )
    simple_dup = []
    for b_tab in inst_small["local_b"]:
        simple_dup.extend([b_tab[1], b_tab[1], 1, 1])
    s_lin = sum(w * x for w, x in zip(ap_real, simple_dup))
    assert s_lin % Np_real == 0
    assert 0 < s_lin // Np_real < 8 * k_real * H0_real < ap_real[0]
    print(
        f"[PASS] Sec 4.2 (prop:pairs): {box_vecs:,} box vectors exhausted (full pairwise gcd); "
        f"real lem:main lifts N'_bits={Np_real.bit_length():,} (unsigned), "
        f"{Np_sig.bit_length():,} (signed < N')"
    )


# ============================================================================
# 5. Section 4.3(2): 2k-dim integral simplex & unimodular gcd basis V
# ============================================================================
def ext_gcd(a: int, b: int):
    """Return (g, x, y) with g > 0 and ax + by = g."""
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        old_r, old_s, old_t = -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def unimodular_lattice_basis(a_list, N):
    """Successive 2-coordinate unimodular gcd reduction of (a_1, ..., a_{2k}, -N)."""
    m = len(a_list)
    dim = m + 1
    row = list(a_list) + [-N]
    U = [[1 if i == j else 0 for j in range(dim)] for i in range(dim)]
    max_step_entry = 0
    for t in range(1, dim):
        g, alpha, beta = ext_gcd(row[0], row[t])
        assert alpha * row[0] + beta * row[t] == g
        p = -row[t] // g
        q = row[0] // g
        assert alpha * q - beta * p == 1
        max_step_entry = max(max_step_entry, abs(alpha), abs(beta), abs(p), abs(q))
        for i in range(dim):
            u0, ut = U[i][0], U[i][t]
            U[i][0] = u0 * alpha + ut * beta
            U[i][t] = u0 * p + ut * q
        row[0] = g
        row[t] = 0
    assert row[0] == 1 and all(x == 0 for x in row[1:])
    V = [[U[i][j] for j in range(1, dim)] for i in range(m)]
    return V, U, max_step_entry


def exact_det_bareiss(M):
    n = len(M)
    A = [list(r) for r in M]
    prev = 1
    sign = 1
    for k in range(n - 1):
        piv = None
        for r in range(k, n):
            if A[r][k] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        pk = A[k][k]
        for r in range(k + 1, n):
            ark = A[r][k]
            for c in range(k + 1, n):
                q, rem = divmod(pk * A[r][c] - ark * A[k][c], prev)
                assert rem == 0
                A[r][c] = q
            A[r][k] = 0
        prev = pk
    return sign * A[n - 1][n - 1]


def solve_int_systems_bareiss(V, rhs_list):
    """Exact fraction-free integer Bareiss solver verifying V^{-1} rhs in Z^n for each rhs."""
    n = len(V)
    m_rhs = len(rhs_list)
    A = [list(V[i]) + [rhs_list[j][i] for j in range(m_rhs)] for i in range(n)]
    prev = 1
    for k in range(n):
        piv = next(r for r in range(k, n) if A[r][k] != 0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
        pk = A[k][k]
        for r in range(n):
            if r == k:
                continue
            ark = A[r][k]
            for c in range(k + 1, n + m_rhs):
                q, rem = divmod(pk * A[r][c] - ark * A[k][c], prev)
                assert rem == 0
                A[r][c] = q
            A[r][k] = 0
        prev = pk
    det_val = A[n - 1][n - 1]
    assert det_val != 0
    sols = []
    for j in range(m_rhs):
        sol = []
        for i in range(n):
            q, rem = divmod(A[i][n + j], det_val)
            assert rem == 0
            sol.append(q)
        assert [sum(V[r][c] * sol[c] for c in range(n)) for r in range(n)] == rhs_list[j]
        sols.append(sol)
    return sols


def verify_sec43(instances):
    for inst in instances:
        a_list = [x for pair in zip(inst["A"], inst["B"]) for x in pair]
        N = inst["N"]
        k = inst["k"]
        V, U, max_step = unimodular_lattice_basis(a_list, N)
        for j in range(2 * k):
            col = [V[i][j] for i in range(2 * k)]
            assert sum(a_list[i] * col[i] for i in range(2 * k)) % N == 0
        assert max_step <= 2 * N
        max_V = max(abs(V[r][c]) for r in range(2 * k) for c in range(2 * k))
        assert max_V.bit_length() < 3 * k * N.bit_length()
        assert abs(exact_det_bareiss(U)) == 1
        assert abs(exact_det_bareiss(V)) == N
        rhs_list = [
            [2 * k * N if i == j else 0 for i in range(2 * k)]
            for j in range(2 * k)
        ]
        pt_a1 = [x for b_tab in inst["local_b"] for x in (b_tab[1], 1)]
        rhs_list.append(pt_a1)
        solve_int_systems_bareiss(V, rhs_list)
        assert all(x > 0 for x in pt_a1) and sum(pt_a1) < 2 * k * N

    syn_count = 0
    for k_syn in (3, 4, 5):
        N_syn = (10**120) + 2 * k_syn + 1
        if N_syn % 2 == 0:
            N_syn += 1
        a_syn = [N_syn + 2 * j + 1 for j in range(1, 2 * k_syn + 1)]
        if gcd(*a_syn, N_syn) != 1:
            a_syn[0] += 2
        V_s, U_s, ms_s = unimodular_lattice_basis(a_syn, N_syn)
        assert abs(exact_det_bareiss(U_s)) == 1 and abs(exact_det_bareiss(V_s)) == N_syn
        assert ms_s <= 2 * N_syn
        rhs_syn = [
            [2 * k_syn * N_syn if i == j else 0 for i in range(2 * k_syn)]
            for j in range(2 * k_syn)
        ]
        solve_int_systems_bareiss(V_s, rhs_syn)
        syn_count += 1

    print(
        f"[PASS] Sec 4.3(2) (2k-dim integral simplex & unimodular gcd basis V): "
        f"{len(instances)} full k=2 + {syn_count} synthetic k=3,4,5 instances verified "
        f"(|det U|=1, |det V|=N, integral vertices, max_V_bits < 3*k*log2 N)"
    )


# ============================================================================
# 6. Section 4.4: cor:positive (2k+5, 2k+3, star and planar bipartite SP)
# ============================================================================
def is_bipartite(num_v, edges):
    adj = [[] for _ in range(num_v)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    color = [-1] * num_v
    for s in range(num_v):
        if color[s] != -1:
            continue
        color[s] = 0
        stack = [s]
        while stack:
            u = stack.pop()
            for w in adj[u]:
                if color[w] == -1:
                    color[w] = 1 - color[u]
                    stack.append(w)
                elif color[w] == color[u]:
                    return False
    return True


def is_series_parallel(num_v, edges):
    """A graph is series-parallel iff deleting deg<=1 vertices, suppressing
    deg=2 vertices, and coalescing parallel edges reduces it to <=1 vertex."""
    adj = [dict() for _ in range(num_v)]
    alive = set(range(num_v))
    for u, v in edges:
        if u == v:
            continue
        adj[u][v] = adj[u].get(v, 0) + 1
        adj[v][u] = adj[v].get(u, 0) + 1

    changed = True
    while changed:
        changed = False
        for u in list(alive):
            for v in list(adj[u].keys()):
                if adj[u][v] > 1:
                    adj[u][v] = 1
                    adj[v][u] = 1
                    changed = True
        for u in list(alive):
            deg = sum(adj[u].values())
            if deg == 0 and len(alive) > 1:
                alive.remove(u)
                changed = True
            elif deg == 1:
                v = next(iter(adj[u]))
                del adj[v][u]
                adj[u].clear()
                alive.remove(u)
                changed = True
        for u in list(alive):
            if len(adj[u]) == 2 and sum(adj[u].values()) == 2:
                v1, v2 = list(adj[u].keys())
                del adj[v1][u]
                del adj[v2][u]
                adj[u].clear()
                alive.remove(u)
                if v1 != v2:
                    adj[v1][v2] = adj[v1].get(v2, 0) + 1
                    adj[v2][v1] = adj[v2].get(v1, 0) + 1
                changed = True
    return len(alive) <= 1


def solve_positive_quad_eq(num_v, weighted_edges, target):
    """Independent exact solver for sum c_{ij} X_i X_j = target over Z_{>0}."""
    adj = [[] for _ in range(num_v)]
    for u, v, w in weighted_edges:
        assert u != v and w > 0
        adj[u].append((v, w))
        adj[v].append((u, w))
    assert all(len(a) > 0 for a in adj)
    order = sorted(range(num_v), key=lambda u: (-sum(w for _, w in adj[u]), u))
    vals = [1] * num_v
    rem0 = target - sum(w for _, _, w in weighted_edges)
    if rem0 < 0:
        return []
    sols = []

    def dfs(step, rem):
        u = order[step]
        slope = sum(w * vals[v] for v, w in adj[u])
        if step == num_v - 1:
            if rem % slope == 0:
                vals[u] = 1 + rem // slope
                sols.append(tuple(vals))
                vals[u] = 1
            return
        max_inc = rem // slope
        for inc in range(max_inc + 1):
            vals[u] = 1 + inc
            dfs(step + 1, rem - inc * slope)
        vals[u] = 1

    dfs(0, rem0)
    return sols


def verify_sec44():
    checked_2k5 = 0
    hits_2k5 = 0
    checked_2k3 = 0
    hits_2k3 = 0

    for a, extra_list in [
        ((1, 1, 1), (0, 2, 4)),
        ((2, 3, 5), (0, 3, 5)),
        ((1, 2, 1, 2, 1), (0, 2, 4)),
        ((1, 3, 2, 1, 2), (1, 3)),
    ]:
        k = (len(a) - 1) // 2
        for extra in extra_list:
            K = sum(a) + extra
            orig_all = []
            for X in product(*(range(1, extra + 2) for _ in a)):
                if sum(ai * xi for ai, xi in zip(a, X)) == K:
                    fval = sum(X[2 * i] * X[2 * i + 1] for i in range(k))
                    orig_all.append((X, fval))
            for T in (1, 2, 4, 6):
                orig_sub = {X for X, fv in orig_all if fv <= T}
                J = K + T + 1
                B = k * J * J + J + 1
                D_star = B**3 + B**2 * J + B * K + T + 1
                idx_z, idx_u, idx_v, idx_s, idx_t = 2 * k, 2 * k + 1, 2 * k + 2, 2 * k + 3, 2 * k + 4
                for bipartite_mode in (False, True):
                    edges = []
                    for i in range(k):
                        edges.append((2 * i, 2 * i + 1, 1))
                        edges.append((idx_u, 2 * i, (B**2 + B) * a[2 * i]))
                        hub_y = idx_v if bipartite_mode else idx_u
                        edges.append((hub_y, 2 * i + 1, (B**2 + B) * a[2 * i + 1]))
                    edges.append((idx_u, idx_z, (B**2 + B) * a[2 * k]))
                    edges.append((idx_u, idx_v, B**3))
                    edges.append((idx_u, idx_s, B**2 + 1))
                    edges.append((idx_u, idx_t, B**2))
                    if bipartite_mode:
                        unw = [(u, v) for u, v, _ in edges]
                        assert is_bipartite(2 * k + 5, unw)
                        assert is_series_parallel(2 * k + 5, unw)
                    sols = solve_positive_quad_eq(2 * k + 5, edges, D_star)
                    assert len(sols) == len(orig_sub)
                    assert {sol[: 2 * k + 1] for sol in sols} == orig_sub
                    assert all(sol[idx_u] == 1 and sol[idx_v] == 1 for sol in sols)
                    checked_2k5 += 1
                    hits_2k5 += len(sols)

    for N, a in [(5, (1, 3)), (7, (9, 5)), (7, (3, 5, 9, 11)), (11, (7, 15, 3, 19))]:
        k = len(a) // 2
        for T in range(1, 7):
            orig = set()
            for xy in product(range(1, T + 1), repeat=2 * k):
                if sum(xy[2 * i] * xy[2 * i + 1] for i in range(k)) <= T:
                    if sum(a[j] * xy[j] for j in range(2 * k)) % N == 0:
                        orig.add(xy)
            S = 4 * k * (T + 1) + 1
            lam = N * S
            C = lam * (T + 1) + 1
            rhs = lam * (T + 1) + C
            idx_z, idx_u, idx_v = 2 * k, 2 * k + 1, 2 * k + 2
            for bipartite_mode in (False, True):
                edges = []
                for i in range(k):
                    edges.append((2 * i, 2 * i + 1, lam))
                    edges.append((idx_u, 2 * i, a[2 * i]))
                    hub_y = idx_v if bipartite_mode else idx_u
                    edges.append((hub_y, 2 * i + 1, a[2 * i + 1]))
                edges.append((idx_u, idx_z, N))
                edges.append((idx_u, idx_v, C))
                if bipartite_mode:
                    unw = [(u, v) for u, v, _ in edges]
                    assert is_bipartite(2 * k + 3, unw)
                    assert is_series_parallel(2 * k + 3, unw)
                sols = solve_positive_quad_eq(2 * k + 3, edges, rhs)
                assert len(sols) == len(orig)
                assert {sol[: 2 * k] for sol in sols} == orig
                checked_2k3 += 1
                hits_2k3 += len(sols)

    print(
        f"[PASS] Sec 4.4 (cor:positive): {checked_2k5} (2k+5)-var eqs ({hits_2k5} solutions) & "
        f"{checked_2k3} (2k+3)-var eqs ({hits_2k3} solutions), star + bipartite SP verified"
    )


# ============================================================================
# 7. Section 4.5: prop:paths (P_{4k+3}, P_{4k+7}, P_6+P_3, k P_4+(k+4)P_3, (2k+4)P_4, P_2/P_3)
# ============================================================================
def solve_path_forest(path_edge_lists, target):
    edges = []
    v_idx = 0
    for pe in path_edge_lists:
        for w in pe:
            edges.append((v_idx, v_idx + 1, w))
            v_idx += 1
        v_idx += 1
    return solve_positive_quad_eq(v_idx, edges, target)


def verify_sec45():
    tested = 0
    total_sols = 0

    for N, a, T in [(5, (1, 3), 3), (7, (9, 5), 4), (7, (3, 5, 9, 11), 3)]:
        k = len(a) // 2
        orig = sum(
            1
            for xy in product(range(1, T + 1), repeat=2 * k)
            if sum(xy[2 * i] * xy[2 * i + 1] for i in range(k)) <= T
            and sum(a[j] * xy[j] for j in range(2 * k)) % N == 0
        )
        lam = N * (4 * k * (T + 1) + 1)
        C = lam * (T + 1) + 1
        pe = [N, C]
        for i in range(k):
            pe.extend([a[2 * i], lam, a[2 * i + 1], C])
        assert len(pe) + 1 == 4 * k + 3
        sols = solve_path_forest([pe], (k + 1) * C + lam * (T + 1))
        assert len(sols) == orig
        tested += 1
        total_sols += len(sols)

    for a, K, T in [
        ((1, 1, 1), 3, 1),
        ((1, 2, 1), 6, 2),
        ((1, 2, 3), 8, 3),
        ((1, 1, 1, 1, 1), 5, 2),
        ((1, 2, 1, 1, 2), 8, 2),
    ]:
        k = (len(a) - 1) // 2
        extra = K - sum(a)
        orig = sum(
            1
            for X in product(range(1, extra + 2), repeat=len(a))
            if sum(a[j] * X[j] for j in range(len(a))) == K
            and sum(X[2 * i] * X[2 * i + 1] for i in range(k)) <= T
        )

        # Family 1b: P_{4k+7} with unit matching
        J = K + T + 1
        B = k * J * J + J + 1
        D0 = B**2 * J + B * K + T + 1
        C = D0 + 1
        lin_c = [(B**2 + B) * w for w in a]
        pe47 = [lin_c[2 * k], C]
        for i in range(k):
            pe47.extend([lin_c[2 * i], 1, lin_c[2 * i + 1], C])
        pe47.extend([B**2, 1, C, B**2])
        assert len(pe47) + 1 == 4 * k + 7
        s47 = solve_path_forest([pe47], D0 + (k + 2) * C)
        assert len(s47) == orig
        tested += 1
        total_sols += len(s47)

        # P_6 + P_3 remark
        p6_parts = [[C, lin_c[2 * i], 1, lin_c[2 * i + 1], C] for i in range(k)]
        p6_parts += [[lin_c[2 * k], C], [B**2 + 1, C], [B**2, C]]
        sp6 = solve_path_forest(p6_parts, D0 + (2 * k + 3) * C)
        assert len(sp6) == orig
        tested += 1
        total_sols += len(sp6)

        # Families 2 and 3 via complement trick
        M = 2 * T + 1
        h = k + 3
        row1 = [0] * k + [a[2 * i + 1] for i in range(k)] + [a[2 * i] for i in range(k)] + [a[2 * k], 0, 0, 0]
        rows = [row1]
        for i in range(k):
            r_i = [0] * (3 * k + 4)
            r_i[i] = 1
            r_i[2 * k + i] = 1
            rows.append(r_i)
        rows.append([0] * k + [1] * k + [0] * k + [0, 1, 0, 0])
        rows.append([0] * (3 * k + 2) + [1, 1])
        assert len(rows) == h
        rhss = [K] + [M] * k + [K + 1, T + 1]
        J_p = sum(rhss)
        B_p = k * J_p * J_p + M * J_p + J_p + M * (K + 1) + 1

        def pack_col(col):
            return sum(val * (B_p ** (h + 1) + B_p**j) for j, val in enumerate(col, 1))

        D_pack = pack_col(rhss) + M * (K + 1)
        var_w = [pack_col([rows[j][v] for j in range(h)]) for v in range(3 * k + 4)]
        var_w[3 * k + 1] += M
        var_w[3 * k + 2] += 1
        C_p = D_pack + 1

        fam2 = [[var_w[i], 1, var_w[k + i]] for i in range(k)]
        fam2 += [[var_w[2 * k + j], C_p] for j in range(k + 4)]
        assert len(fam2) == 2 * k + 4
        assert all(len(p) == 3 and p[1] == 1 for p in fam2[:k])
        assert all(len(p) == 2 for p in fam2[k:])
        sols2 = solve_path_forest(fam2, D_pack + (k + 4) * C_p)
        assert len(sols2) == orig
        tested += 1
        total_sols += len(sols2)

        fam3 = [[var_w[i], 1, var_w[k + i]] for i in range(k)]
        fam3 += [[var_w[2 * k + j], C_p, C_p] for j in range(k + 4)]
        assert len(fam3) == 2 * k + 4 and all(len(p) == 3 for p in fam3)
        sols3 = solve_path_forest(fam3, D_pack + 2 * (k + 4) * C_p)
        assert len(sols3) == orig
        tested += 1
        total_sols += len(sols3)

    p2p3_cases = [
        ([[3], [5, 7]], 26),
        ([[3], [5, 7]], 14),
        ([[2, 3], [4, 5], [7]], 25),
        ([[2, 3], [4, 5], [7]], 20),
    ]
    for weights_p2p3, target in p2p3_cases:
        quad_feas = len(solve_path_forest(weights_p2p3, target)) > 0
        flat_w = [w for p in weights_p2p3 for w in p]
        lin_feas = any(
            sum(w * y for w, y in zip(flat_w, ys)) == target
            for ys in product(*(range(1, target // w + 1) for w in flat_w))
        )
        assert quad_feas == lin_feas

    print(
        f"[PASS] Sec 4.5 (prop:paths): {tested} path/forest equations ({total_sols} solutions) "
        f"+ {len(p2p3_cases)} P2/P3 FPT feasibility checks verified"
    )


# ============================================================================
# 8. Section 4.6: Hilbert series layers & regraded total degree
# ============================================================================
def verify_sec46():
    checked_layers = 0
    checked_monomials = 0
    for a, extra in [
        ((1, 2, 3), 4),
        ((2, 3, 5), 6),
        ((1, 2, 1, 3, 2), 5),
        ((3, 1, 2, 2, 1), 4),
    ]:
        k = (len(a) - 1) // 2
        D = extra
        layer_h1 = []
        layer_h2 = []
        for v in product(*(range(D // w + 1) for w in a)):
            if sum(ai * vi for ai, vi in zip(a, v)) != D:
                continue
            h1 = 0
            h2 = 0
            for c in product(*(range(v[j] + 1) for j in range(2 * k))):
                h1 += 1
                checked_monomials += 1
                active_pairs = {j // 2 for j in range(2 * k) if c[j] > 0}
                if len(active_pairs) <= 1:
                    h2 += 1
            x = [vi + 1 for vi in v]
            F_xy = sum(x[2 * i] * x[2 * i + 1] for i in range(k))
            assert h1 == prod(x[: 2 * k])
            assert h2 == 1 + sum((v[2 * i] + 1) * (v[2 * i + 1] + 1) - 1 for i in range(k))
            assert h2 == F_xy - k + 1
            layer_h1.append(h1)
            layer_h2.append(h2)
            checked_layers += 1

        regraded_h1 = []
        regraded_h2 = []
        for vp in product(range(D + 1), repeat=len(a)):
            if sum(vp) != D:
                continue
            if all(vp[j] % a[j] == 0 for j in range(len(a))):
                v = [vp[j] // a[j] for j in range(len(a))]
                regraded_h1.append(prod(v[j] + 1 for j in range(2 * k)))
                regraded_h2.append(1 + sum((v[2 * i] + 1) * (v[2 * i + 1] + 1) - 1 for i in range(k)))
        assert sorted(regraded_h1) == sorted(layer_h1)
        assert sorted(regraded_h2) == sorted(layer_h2)

    print(
        f"[PASS] Sec 4.6 (Hilbert series): {checked_layers} fine degrees, "
        f"{checked_monomials:,} monomials + regraded total-degree multiset verified"
    )


def main():
    parser = argparse.ArgumentParser(
        description="Deterministic exact-arithmetic verification suite for paper/quadratic.tex."
    )
    parser.add_argument(
        "--large",
        action="store_true",
        help="Also construct and verify the two k=3, n=3 instances (3.02M-bit and 4.31M-bit moduli).",
    )
    args = parser.parse_args()

    print("=== Standalone Verification Suite: lattice-quadratic-iqp ===")
    verify_sec21()
    insts = verify_full_constructions(run_large=args.large)
    verify_sec42(insts[1])
    verify_sec43(insts[:7])
    verify_sec44()
    verify_sec45()
    verify_sec46()
    mode_str = "DEFAULT + LARGE" if args.large else "DEFAULT"
    print(f"=== ALL CHECKS PASSED ({mode_str}) ===")


if __name__ == "__main__":
    main()
