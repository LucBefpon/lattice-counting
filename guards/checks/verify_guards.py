#!/usr/bin/env python3
"""Standalone standard-library verification suite for paper/guards.tex.

100% deterministic, stdlib-only, fast runtime (< 30s).
Verifies every geometric and arithmetic construction in Sections 2-6:
  1. Single-block exact rational 2D vertex integrality at z = 0, 1, 2 (k = 2, n = 3).
  2. Theorem 3.1 eq. (3.3) lattice-count forward differences at dilations m = 1, 2
     and eq. (3.2) exact 4D volume polynomial for k = 2, n = 3 (c_2 = 0, 1, 2, 3),
     plus Corollary 3.2 binary single-query volume decoding.
  3. Theorem 4.1 single unary lattice-count CRT recovery:
     - k = 2, n = 3 (q_1 = 11, c_2 = 0, 1, 2, 3) + negative control without inclined rows.
     - k = 3, n = 3 (two primes q_1 = 11, q_2 = 13, P_3 and K_3) + negative control.
  4. Theorem 5.1 + Lemma 5.2: 100% exact rational 4D convex hull (beneath-beyond) for
     k = 2, n in {2, 3} across all edge counts: every listed point is a vertex, labeled
     facet lattice is invariant across t in {1, 2, 3}/1000, and [t^2](4! vol_4(K_t)) = 4 c_2.
  5. Section 6 transfers: Eulerian h_q^* multipliers (eq. 6.2) and Lemma 6.2 prism-pyramid
     nonvanishing (eq. 6.3-6.4).
"""
from __future__ import annotations

import math
from fractions import Fraction
from itertools import combinations


def crt_pair(a1: int, m1: int, a2: int, m2: int):
    g = math.gcd(m1, m2)
    assert (a1 - a2) % g == 0
    m1_p, m2_p = m1 // g, m2 // g
    inv = pow(m1_p, -1, m2_p)
    t = ((a2 - a1) // g * inv) % m2_p
    mod = m1 * m2_p
    return (a1 + m1 * t) % mod, mod


def crt_list(congs):
    a, m = 0, 1
    for ai, mi in congs:
        a, m = crt_pair(a, m, ai % mi, mi)
    return a, m


def count_cliques(n: int, edges, k: int) -> int:
    adj = set((min(u, v), max(u, v)) for u, v in edges if u != v)
    cnt = 0
    for comb in combinations(range(1, n + 1), k):
        if all((comb[i], comb[j]) in adj for i in range(k) for j in range(i + 1, k)):
            cnt += 1
    return cnt


def lagrange_interpolate_coeffs(xs, ys):
    n = len(xs)
    res = [Fraction(0)] * n
    for i in range(n):
        poly = [Fraction(1)]
        denom = Fraction(1)
        for j in range(n):
            if i == j:
                continue
            denom *= (xs[i] - xs[j])
            new_poly = [Fraction(0)] * (len(poly) + 1)
            for k, c in enumerate(poly):
                new_poly[k] -= c * xs[j]
                new_poly[k + 1] += c
            poly = new_poly
        weight = ys[i] / denom
        for k in range(n):
            res[k] += poly[k] * weight
    return res


def exact_2d_area_from_halfspaces(halfspaces):
    """Exact area and vertices of 2D polygon {a x + b y <= c}."""
    verts = []
    m = len(halfspaces)
    for i in range(m):
        a1, b1, c1 = halfspaces[i]
        for j in range(i + 1, m):
            a2, b2, c2 = halfspaces[j]
            det = a1 * b2 - a2 * b1
            if det == 0:
                continue
            x = Fraction(c1 * b2 - c2 * b1, det)
            y = Fraction(a1 * c2 - a2 * c1, det)
            if all(a * x + b * y <= c for a, b, c in halfspaces):
                if (x, y) not in verts:
                    verts.append((x, y))
    if len(verts) < 3:
        return Fraction(0), verts
    cx = sum(v[0] for v in verts) / len(verts)
    cy = sum(v[1] for v in verts) / len(verts)
    verts.sort(key=lambda v: math.atan2(float(v[1] - cy), float(v[0] - cx)))
    area2 = Fraction(0)
    for i in range(len(verts)):
        x1, y1 = verts[i]
        x2, y2 = verts[(i + 1) % len(verts)]
        area2 += x1 * y2 - x2 * y1
    return abs(area2) / 2, verts


def det3_q(B):
    return (
        B[0][0] * (B[1][1] * B[2][2] - B[1][2] * B[2][1])
        - B[0][1] * (B[1][0] * B[2][2] - B[1][2] * B[2][0])
        + B[0][2] * (B[1][0] * B[2][1] - B[1][1] * B[2][0])
    )


def det4_q(A):
    s = Fraction(0)
    for j in range(4):
        sub = [[A[r][c] for c in range(4) if c != j] for r in range(1, 4)]
        s += ((-1) ** j) * A[0][j] * det3_q(sub)
    return s


def plane_normal_4d(p0, p1, p2, p3):
    """Return outward normal n with <n, p_i> = 1 (for 0 strictly interior), or None."""
    M = [list(p0), list(p1), list(p2), list(p3)]
    if det4_q(M) == 0:
        return None
    aug = [row[:] + [Fraction(1)] for row in M]
    for col in range(4):
        piv = next(r for r in range(col, 4) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [v / pv for v in aug[col]]
        for r in range(4):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(5)]
    return tuple(aug[r][4] for r in range(4))


def exact_4d_hull_volume_and_vertices(points):
    """Exact rational 4D convex hull (beneath-beyond) for polytope with 0 strictly interior."""
    m = len(points)
    t0 = [i for i, p in enumerate(points) if p[2] == 0 and p[3] == 0][:3]
    t1 = [i for i, p in enumerate(points) if p[0] == 0 and p[1] == 0][:3]
    assert len(t0) == 3 and len(t1) == 3
    init_idx = set(t0 + t1)
    facets = {}
    for e0 in combinations(t0, 2):
        for e1 in combinations(t1, 2):
            fv = tuple(sorted(e0 + e1))
            nrm = plane_normal_4d(*(points[idx] for idx in fv))
            assert nrm is not None
            for idx in init_idx:
                assert sum(nrm[c] * points[idx][c] for c in range(4)) <= 1
            facets[fv] = nrm
    assert len(facets) == 9

    for idx in range(m):
        if idx in init_idx:
            continue
        p = points[idx]
        visible = [fv for fv, nrm in facets.items() if sum(nrm[c] * p[c] for c in range(4)) > 1]
        assert visible, f"Point {idx} not strictly outside current hull"
        ridge_count = {}
        for fv in visible:
            for drop in range(4):
                ridge = tuple(fv[j] for j in range(4) if j != drop)
                ridge_count[ridge] = ridge_count.get(ridge, 0) + 1
        horizon = [r for r, cnt in ridge_count.items() if cnt == 1]
        for fv in visible:
            del facets[fv]
        for r in horizon:
            new_fv = tuple(sorted(r + (idx,)))
            new_nrm = plane_normal_4d(*(points[j] for j in new_fv))
            assert new_nrm is not None
            facets[new_fv] = new_nrm

    exact_facets = {}
    for fv, nrm in facets.items():
        for p in points:
            assert sum(nrm[c] * p[c] for c in range(4)) <= 1
        if nrm not in exact_facets:
            on_f = tuple(i for i, p in enumerate(points) if sum(nrm[c] * p[c] for c in range(4)) == 1)
            exact_facets[nrm] = on_f

    norm_vol = Fraction(0)
    vset = set()
    for fv in facets:
        norm_vol += abs(det4_q([list(points[j]) for j in fv]))
        vset.update(fv)
    return norm_vol, vset, exact_facets


def test_h_blocks_and_perturb():
    print("=== 1. Sections 2-3: Real vertex integrality, Theorem 3.1 & Corollary 3.2 ===")
    n, k = 3, 2
    r = 2 * n + 1
    L = k + 3
    M = 2 * r * L
    U = r * M + 3

    # 1a. Single-block exact rational 2D vertex integrality at z = 0, 1, 2
    block_areas = []
    for z in range(k + 1):
        hs = [(-1, 0, 0), (1, 0, M), (0, -1, 0), (0, 1, U)]
        for j in range(1, r + 1):
            hs.append((j, -1, L * j * j))
        for i in range(1, n + 1):
            j = 2 * i
            hs.append((j * (1 + z) + 1, -(1 + z), (1 + z) * L * j * j + 2 * L * j + L - z))
            hs.append((j * (1 + z) - 1, -(1 + z), (1 + z) * L * j * j - 2 * L * j + L - z))
        area, verts = exact_2d_area_from_halfspaces(hs)
        for vx, vy in verts:
            assert vx.denominator == 1 and vy.denominator == 1
        block_areas.append(area)
    print("  [PASS] Single-block 2D real vertex integrality verified at z=0,1,2.")

    # 1b. Theorem 3.1 eq. (3.3) exact lattice counts at dilations m = 1, 2 for c_2 = 0, 1, 2, 3
    graphs = [[], [(1, 2)], [(1, 2), (2, 3)], [(1, 2), (2, 3), (1, 3)]]
    for m_dil in (1, 2):
        # Preclassify integer points in a single dilated block m*P_z for z = 0..k
        by_z = []
        for z in range(k + 1):
            pts_by_type = {}
            for X in range(m_dil * M + 1):
                y_lo = 0
                for j in range(1, r + 1):
                    y_lo = max(y_lo, j * X - m_dil * L * j * j)
                for i in range(1, n + 1):
                    j = 2 * i
                    rhs_t = abs(X - 2 * m_dil * L * j) - m_dil * L + m_dil * z
                    c_div = (rhs_t + z) // (1 + z) if rhs_t >= 0 else -((-rhs_t) // (1 + z))
                    # Exact ceil(rhs_t / (1+z))
                    c_div = math.ceil(Fraction(rhs_t, 1 + z))
                    y_lo = max(y_lo, j * X - m_dil * L * j * j + c_div)
                # Active points have some even slack < 2*m_dil; handle all Y in [y_lo, m_dil*U]
                # Fast exact scan: only Y where some even slack < 2*m_dil can be active
                active_ys = {}
                for i in range(1, n + 1):
                    j = 2 * i
                    base_y = j * X - m_dil * L * j * j
                    lo_h = max(0, y_lo - base_y)
                    hi_h = min(2 * m_dil - 1, m_dil * U - base_y)
                    for h in range(lo_h, hi_h + 1):
                        Y = base_y + h
                        assert Y not in active_ys
                        active_ys[Y] = (i, h)
                high_cnt = max(0, m_dil * U - y_lo + 1) - len(active_ys)
                if high_cnt > 0:
                    pts_by_type[None] = pts_by_type.get(None, 0) + high_cnt
                for typ in active_ys.values():
                    pts_by_type[typ] = pts_by_type.get(typ, 0) + 1
            by_z.append(pts_by_type)

        for edges in graphs:
            c2 = count_cliques(n, edges, k)
            adj = set((min(u, v), max(u, v)) for u, v in edges)
            counts_z = []
            for z in range(k + 1):
                tot = 0
                for t1, n1 in by_z[z].items():
                    for t2, n2 in by_z[z].items():
                        ok = True
                        if t1 is not None and t2 is not None:
                            i1, h1 = t1
                            i2, h2 = t2
                            if not (i1 < i2 and (i1, i2) in adj):
                                if h1 + h2 < 2 * m_dil:
                                    ok = False
                        if ok:
                            tot += n1 * n2
                counts_z.append(tot)
            diff2 = counts_z[2] - 2 * counts_z[1] + counts_z[0]
            expected = math.factorial(k) * ((-m_dil * (m_dil + 1)) ** k) * c2
            assert diff2 == expected
    print("  [PASS] Theorem 3.1 eq. (3.3) lattice forward differences verified at m=1 and m=2 for c_2=0,1,2,3.")

    # 1c. Theorem 3.1 eq. (3.2) exact 4D volume polynomial + Corollary 3.2 binary decoding
    # Exact 2D high-region area (s_j >= 2 for all even j) via halfspaces:
    hs_high = [(-1, 0, 0), (1, 0, M), (0, -1, 0), (0, 1, U)]
    for j in range(1, r + 1):
        delta_j = 2 if j % 2 == 0 else 0
        hs_high.append((j, -1, L * j * j - delta_j))
    A_high, _ = exact_2d_area_from_halfspaces(hs_high)
    # Active-strip integrals over h in [0, 2]:
    # width(h, z) = 2*(L + h + z*(h - 1)) for h in [0, 1], and 2*(L + h) for h in [1, 2].
    # For one block active (unconstrained h in [0,2]):
    # int_0^1 2*(L+h+z*(h-1)) dh = 2*L + 1 - z; int_1^2 2*(L+h) dh = 2*L + 3 -> total 4*L + 4 - z.
    # For forbidden pair (h1 + h2 >= 2 on [0,2]^2):
    # Split [0,2]^2 into:
    #   [1,2]x[1,2]: all pass -> (2L+3)^2
    #   [0,1]x[1,2] with h1+h2>=2: h2 in [2-h1, 2] -> int_0^1 2*(L+h1+z*(h1-1)) * (int_{2-h1}^2 2*(L+h2) dh2) dh1
    #   [1,2]x[0,1]: identical by symmetry!
    #   [0,1]x[0,1]: measure 0 with h1+h2>=2.
    # Compute exact integral int_0^1 (L+h+z*(h-1)) * (2*L*h + 4*h - h^2) dh symbolically via Fraction!
    # int_0^1 (h^p) dh = 1/(p+1)
    def poly_int01(p):
        return sum(c / (deg + 1) for deg, c in enumerate(p))

    def poly_mul(p, q):
        out = [Fraction(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                out[i + j] += a * b
        return out

    def exact_4d_volume(edges, z_val: Fraction) -> Fraction:
        adj = set((min(u, v), max(u, v)) for u, v in edges)
        A_act = Fraction(4 * L + 4) - z_val
        # Check single-block total area matches A_high + n * A_act!
        if z_val.denominator == 1 and 0 <= int(z_val) <= k:
            assert A_high + n * A_act == block_areas[int(z_val)]
        # Forbidden pair integral on [0,2]^2 cap {h1+h2 >= 2}
        # int_{2-h1}^2 2*(L+h2) dh2 = 2*L*h1 + (4 - (2-h1)^2) = (2L+4)*h1 - h1^2
        w_lo = [Fraction(2 * L) - 2 * z_val, Fraction(2) + 2 * z_val]
        strip_hi = [Fraction(0), Fraction(2 * L + 4), Fraction(-1)]
        cross_int = poly_int01(poly_mul(w_lo, strip_hi))
        A_forb = Fraction((2 * L + 3) ** 2) + 2 * cross_int
        A_allow = A_act * A_act
        n_allow = count_cliques(n, edges, k)
        n_forb = n * n - n_allow
        return (
            A_high * A_high
            + 2 * A_high * n * A_act
            + n_allow * A_allow
            + n_forb * A_forb
        )

    D_cor = math.factorial(k) * math.factorial(2 * k)
    B_cor = D_cor * (n ** k) + 1
    for edges in graphs:
        c2 = count_cliques(n, edges, k)
        zs = [Fraction(z) for z in range(k + 1)]
        vs = [exact_4d_volume(edges, z) for z in zs]
        coeffs = lagrange_interpolate_coeffs(zs, vs)
        assert coeffs[k] == ((-1) ** k) * c2
        # Verify Corollary 3.2 binary single-query volume recovery at z = 1/B_cor!
        V_star = (Fraction(B_cor) ** (2 * k)) * exact_4d_volume(edges, Fraction(1, B_cor))
        lhs = Fraction(D_cor) * V_star / (Fraction(B_cor) ** k)
        assert lhs.denominator == 1
        rec = (((-1) ** k) * int(lhs) % B_cor) // D_cor
        assert rec == c2
    print("  [PASS] Theorem 3.1 eq. (3.2) exact 4D volume & Corollary 3.2 binary decoding verified for c_2=0,1,2,3.")


def test_single_unary_query():
    print("=== 2. Section 4: Theorem 4.1 single unary query (k=2 & k=3 two-prime CRT) ===")

    # 2a. k = 2, n = 3, q_1 = 11
    n, k = 3, 2
    r = 2 * n + 1
    q1 = 11
    L_p = q1
    r_p = 2 * n * (k - 1) + 1
    M_p = 2 * r_p * L_p
    U_p = r_p * M_p + 3
    R_u = q1 * q1
    L_u = R_u * ((M_p + 2) ** 2)
    M_u = (2 * r + 6) * L_u
    U_u = (r + 2) * M_u + 3
    D1, D2 = (2 * r + 2) * L_u, (2 * r + 4) * L_u

    assigned = {}
    for t_lbl in range(1, n + 1):
        j_idx = 2 * t_lbl
        C_cen = 2 * L_p * j_idx
        z_minus = C_cen + L_p + 1
        z_plus = z_minus - q1
        assert z_plus not in assigned and z_minus not in assigned
        assigned[z_plus] = (t_lbl, 0, +1)
        assigned[z_minus] = (t_lbl, 0, -1)

    def F_high_base(b_val):
        tot = (M_u + 1) * (U_u + 1)
        for j in range(1, r + 1):
            d_prev = 0 if j == 1 else (b_val if (j - 1) % 2 == 1 else 2)
            d_curr = b_val if j % 2 == 1 else 2
            wj = (2 * j - 1) * L_u + d_prev - d_curr
            tot -= (M_u - wj + 1) * (M_u - wj) // 2
        return tot

    tri_pairs = {}
    for x in range(q1):
        for y in range(q1):
            val = (x * (x + 1) // 2 + y * (y + 1) // 2) % q1
            tri_pairs.setdefault(val, (x, y))
    assert len(tri_pairs) == q1

    b1_vals, c11_vals, c12_vals = [], [], []
    for s in range(M_p + 1):
        base_band = R_u * ((s + 1) ** 2)
        target_W = assigned[s][2] % q1 if s in assigned else 0
        b_mod = ((2 * L_u + 3 - target_W) * pow(2, -1, q1)) % q1
        b_s = base_band + ((b_mod - base_band) % q1)
        Fb = F_high_base(b_s) % q1
        u1, u2 = tri_pairs[Fb]
        c1_mod = (D1 + b_s - M_u + u1) % q1
        c1_s = base_band + ((c1_mod - base_band) % q1)
        c2_mod = (D2 + c1_s - M_u + u2) % q1
        c2_s = base_band + ((c2_mod - base_band) % q1)
        T1, T2 = D1 + b_s - c1_s, D2 + c1_s - c2_s
        Fa = F_high_base(b_s) - (M_u - T1 + 1) * (M_u - T1) // 2 - (M_u - T2 + 1) * (M_u - T2) // 2
        assert Fa % q1 == 0 and (2 * L_u + 3 - 2 * b_s) % q1 == target_W
        b1_vals.append(b_s)
        c11_vals.append(c1_s)
        c12_vals.append(c2_s)

    for arr in (b1_vals, c11_vals, c12_vals):
        slopes = [arr[s + 1] - arr[s] for s in range(M_p)]
        assert all(slopes[i] < slopes[i + 1] for i in range(len(slopes) - 1)) and all(sl > 0 for sl in slopes)

    for edges in ([], [(1, 2)], [(1, 2), (2, 3)], [(1, 2), (2, 3), (1, 3)]):
        c2 = count_cliques(n, edges, k)
        adj = set((min(u, v), max(u, v)) for u, v in edges)
        A_total = 0
        A_no_inclined = 0
        for s in range(M_p + 1):
            y2_lo = max(0, max(j * s - L_p * j * j for j in range(1, r_p + 1)))
            b2_active = []
            for t_lbl in range(1, n + 1):
                j_idx = 2 * t_lbl
                y0 = j_idx * s - L_p * j_idx * j_idx
                for h_val in (0, 1):
                    if y0 + h_val >= y2_lo:
                        assert abs(s - 2 * L_p * j_idx) <= L_p + h_val
                        b2_active.append((t_lbl, h_val))
            b2_high_cnt = (U_p - y2_lo + 1) - len(b2_active)
            b_s, c1_s, c2_s = b1_vals[s], c11_vals[s], c12_vals[s]
            W1 = 2 * L_u + 3 - 2 * b_s
            m1_h0 = W1 - 2 * q1
            m1_h0_no_inc = 2 * (L_u - b_s) + 1  # width without inclined rows (4.6): W1 - 2
            m1_h1 = W1
            T1, T2 = D1 + b_s - c1_s, D2 + c1_s - c2_s
            m1_high = F_high_base(b_s) - (M_u - T1 + 1) * (M_u - T1) // 2 - (M_u - T2 + 1) * (M_u - T2) // 2

            for with_inc, h0_mult in ((True, m1_h0), (False, m1_h0_no_inc)):
                m1_total = m1_high + n * (h0_mult + m1_h1)
                slice_cnt = b2_high_cnt * m1_total
                for t_lbl, h2 in b2_active:
                    slice_cnt += m1_high
                    for i1 in range(1, n + 1):
                        allowed = (i1 < t_lbl) and ((i1, t_lbl) in adj)
                        for h1, m1_val in ((0, h0_mult), (1, m1_h1)):
                            if allowed or (h1 + h2 >= 2):
                                slice_cnt += m1_val
                if with_inc:
                    A_total += slice_cnt
                else:
                    A_no_inclined += slice_cnt
        assert A_total % q1 == (2 * c2) % q1
        # Negative control: removing inclined rows shifts h0 multiplicity by -2 mod q1 instead of 0!
        assert A_no_inclined % q1 != A_total % q1 or c2 == 0
    print("  [PASS] Theorem 4.1 (k=2, n=3, q_1=11): exact across c_2=0,1,2,3 + negative control verified.")

    # 2b. k = 3, n = 3, TWO primes q_1 = 11, q_2 = 13 (product-modulus q_1*q_2 CRT)
    k3, n3 = 3, 3
    q_p3 = [11, 13]
    Q3 = 13
    r3 = 2 * n3 + 1
    L_p3 = Q3
    r_p3 = 2 * n3 * (k3 - 1) + 1
    M_p3 = 2 * r_p3 * L_p3
    U_p3 = r_p3 * M_p3 + 3
    R_u3 = Q3 * Q3
    L_u3 = R_u3 * ((M_p3 + 2) ** 2)
    M_u3 = (2 * r3 + 6) * L_u3
    U_u3 = (r3 + 2) * M_u3 + 3
    D1_3, D2_3 = (2 * r3 + 2) * L_u3, (2 * r3 + 4) * L_u3

    def F_high_base3(b_val):
        tot = (M_u3 + 1) * (U_u3 + 1)
        for j in range(1, r3 + 1):
            d_prev = 0 if j == 1 else (b_val if (j - 1) % 2 == 1 else 2)
            d_curr = b_val if j % 2 == 1 else 2
            wj = (2 * j - 1) * L_u3 + d_prev - d_curr
            tot -= (M_u3 - wj + 1) * (M_u3 - wj) // 2
        return tot

    assigned3 = {}
    idx_even = 0
    for t_lbl in range(1, n3 + 1):
        for i_idx in range(k3 - 1):
            idx_even += 1
            j_idx = 2 * idx_even
            C_cen = 2 * L_p3 * j_idx
            z_minus = C_cen + L_p3 + 1
            z_plus = z_minus - q_p3[i_idx]
            assigned3[z_plus] = (t_lbl, i_idx, +1)
            assigned3[z_minus] = (t_lbl, i_idx, -1)

    tri3 = {}
    for qp in q_p3:
        mp = {}
        for x in range(qp):
            for y in range(qp):
                mp.setdefault((x * (x + 1) // 2 + y * (y + 1) // 2) % qp, (x, y))
        tri3[qp] = mp

    block_mults3 = [[], []]
    block_mults3_noinc = [[], []]
    for s in range(M_p3 + 1):
        base_b = R_u3 * ((s + 1) ** 2)
        for a_blk in range(k3 - 1):
            if s not in assigned3:
                mod_m, tW = q_p3[a_blk], 0
            else:
                _, i_ass, eps_ass = assigned3[s]
                if a_blk == i_ass:
                    mod_m, tW = q_p3[i_ass], eps_ass % q_p3[i_ass]
                else:
                    mod_m, tW = q_p3[a_blk] * q_p3[i_ass], 0
            b_mod = ((2 * L_u3 + 3 - tW) * pow(2, -1, mod_m)) % mod_m
            b_s = base_b + ((b_mod - base_b) % mod_m)
            Fb = F_high_base3(b_s)
            ps_div = [qp for qp in q_p3 if mod_m % qp == 0]
            u1_m = crt_list([(tri3[qp][Fb % qp][0], qp) for qp in ps_div])[0]
            u2_m = crt_list([(tri3[qp][Fb % qp][1], qp) for qp in ps_div])[0]
            c1_s = base_b + (((D1_3 + b_s - M_u3 + u1_m) % mod_m - base_b) % mod_m)
            c2_s = base_b + (((D2_3 + c1_s - M_u3 + u2_m) % mod_m - base_b) % mod_m)
            T1, T2 = D1_3 + b_s - c1_s, D2_3 + c1_s - c2_s
            Fa = F_high_base3(b_s) - (M_u3 - T1 + 1) * (M_u3 - T1) // 2 - (M_u3 - T2 + 1) * (M_u3 - T2) // 2
            Wa = 2 * L_u3 + 3 - 2 * b_s
            assert Fa % mod_m == 0 and Wa % mod_m == tW
            block_mults3[a_blk].append((Wa - 2 * q_p3[a_blk], Wa, Fa))
            block_mults3_noinc[a_blk].append((Wa - 2, Wa, Fa))

    for edges in ([(1, 2), (2, 3)], [(1, 2), (2, 3), (1, 3)]):
        c3 = count_cliques(n3, edges, k3)
        adj = set((min(u, v), max(u, v)) for u, v in edges)

        def eval_k3(mults_table):
            tot = 0
            for s in range(M_p3 + 1):
                y3_lo = max(0, max(j * s - L_p3 * j * j for j in range(1, r_p3 + 1)))
                b3_active = []
                idx_e = 0
                for t_lbl in range(1, n3 + 1):
                    for _i in range(k3 - 1):
                        idx_e += 1
                        j_idx = 2 * idx_e
                        y0 = j_idx * s - L_p3 * j_idx * j_idx
                        for h_val in (0, 1):
                            if y0 + h_val >= y3_lo:
                                b3_active.append((t_lbl, h_val))
                b3_high = (U_p3 - y3_lo + 1) - len(b3_active)
                st0 = [('H', mults_table[0][s][2])] + [((i, 0), mults_table[0][s][0]) for i in range(1, n3 + 1)] + [((i, 1), mults_table[0][s][1]) for i in range(1, n3 + 1)]
                st1 = [('H', mults_table[1][s][2])] + [((i, 0), mults_table[1][s][0]) for i in range(1, n3 + 1)] + [((i, 1), mults_table[1][s][1]) for i in range(1, n3 + 1)]
                st2 = [('H', b3_high)] + [((t_lbl, h_val), 1) for t_lbl, h_val in b3_active]

                def pair_ok(sA, sB):
                    if sA == 'H' or sB == 'H':
                        return True
                    iA, hA = sA
                    iB, hB = sB
                    return (iA < iB and (iA, iB) in adj) or (hA + hB >= 2)

                slice_sum = 0
                for k0, m0 in st0:
                    for k1, m1 in st1:
                        if not pair_ok(k0, k1):
                            continue
                        p01 = m0 * m1
                        for k2, m2 in st2:
                            if pair_ok(k0, k2) and pair_ok(k1, k2):
                                slice_sum += p01 * m2
                tot += slice_sum
            return tot

        A3_tot = eval_k3(block_mults3)
        assert A3_tot % q_p3[0] == (2 * c3 * (-2 * q_p3[1])) % q_p3[0]
        assert A3_tot % q_p3[1] == (2 * c3 * (-2 * q_p3[0])) % q_p3[1]
        r0 = (A3_tot * pow((2 * (-2 * q_p3[1])) % q_p3[0], -1, q_p3[0])) % q_p3[0]
        r1 = (A3_tot * pow((2 * (-2 * q_p3[0])) % q_p3[1], -1, q_p3[1])) % q_p3[1]
        assert crt_pair(r0, q_p3[0], r1, q_p3[1])[0] == c3

        # Negative control: removing inclined rows changes the CRT residues
        A3_bad = eval_k3(block_mults3_noinc)
        assert (A3_bad % q_p3[0], A3_bad % q_p3[1]) != (A3_tot % q_p3[0], A3_tot % q_p3[1])
    print("  [PASS] Theorem 4.1 (k=3, n=3, two primes q_1=11, q_2=13): exact CRT recovery for P_3 & K_3 + negative control.")


def test_v_polytope_exact_4d_hull():
    print("=== 3. Section 5: Theorem 5.1 & Lemma 5.2 exact rational 4D V-polytope convex hull ===")
    k = 2
    total_hulls = 0
    for n_v, edge_sets in (
        (2, [[], [(1, 2)]]),
        (3, [[], [(1, 2)], [(1, 2), (2, 3)], [(1, 2), (2, 3), (1, 3)]]),
    ):
        r_v = 2 * n_v + 1
        C_v = r_v * r_v + 1
        rho_v = Fraction(1, 20 * C_v)
        for edges in edge_sets:
            c2 = count_cliques(n_v, edges, k)
            adj = set((min(u, v), max(u, v)) for u, v in edges)
            ts_v = [Fraction(1, 1000), Fraction(2, 1000), Fraction(3, 1000)]
            vols = []
            facet_sets = []
            for t_v in ts_v:
                pts = []

                def p_j(j):
                    return (Fraction(j), Fraction(j * j - C_v))

                p_star = (Fraction(0), Fraction(C_v))
                for plane in (0, 1):
                    def emb(xy):
                        return (xy[0], xy[1], Fraction(0), Fraction(0)) if plane == 0 else (Fraction(0), Fraction(0), xy[0], xy[1])

                    pts.append(emb(p_star))
                    for j in [-1] + list(range(1, r_v + 1, 2)):
                        pts.append(emb(p_j(j)))
                    for i_lbl in range(1, n_v + 1):
                        px, py = p_j(2 * i_lbl)
                        pts.append(emb((px, py - t_v)))
                for i1 in range(1, n_v + 1):
                    for i2 in range(1, n_v + 1):
                        if not (i1 < i2 and (i1, i2) in adj):
                            x1, y1 = p_j(2 * i1)
                            x2, y2 = p_j(2 * i2)
                            denom = 2 - rho_v
                            pts.append((x1 / denom, y1 / denom, x2 / denom, y2 / denom))
                nvol, vset, fdict = exact_4d_hull_volume_and_vertices(pts)
                assert len(vset) == len(pts)
                vols.append(nvol)
                facet_sets.append(set(fdict.values()))
                total_hulls += 1
            assert facet_sets[0] == facet_sets[1] == facet_sets[2]
            poly_v = lagrange_interpolate_coeffs(ts_v, vols)
            assert poly_v[2] == (2 ** k) * c2
    print(f"  [PASS] Computed {total_hulls} exact rational 4D convex hulls (n=2,3): all points vertices, invariant facet lattice, [t^2] V_v == 4 c_2.")


def test_ehrhart_transfers():
    print("=== 4. Section 6: Eulerian h_q^* multipliers & Lemma 6.2 prism-pyramid nonvanishing ===")
    # 4a. Eulerian leading multipliers c_d > 0 for h_q^*(DP), d = 2..8, 1 <= q <= d
    for d in range(2, 9):
        for q in range(1, d + 1):
            c_d = sum(((-1) ** (q - u)) * math.comb(d + 1, q - u) * (u ** d) for u in range(q + 1))
            assert c_d > 0
            # Verify eq. (6.2) identity on a test Ehrhart polynomial E(m) = (m+1)^d
            D_test = 3
            lhs = sum(((-1) ** (q - u)) * math.comb(d + 1, q - u) * ((D_test * u + 1) ** d) for u in range(q + 1))
            rhs = sum(
                math.comb(d, j) * (D_test ** j)
                * sum(((-1) ** (q - u)) * math.comb(d + 1, q - u) * (u ** j) for u in range(q + 1))
                for j in range(d + 1)
            )
            assert lhs == rhs

    # 4b. Lemma 6.2: c_d(1) != 0 or c_d(2) != 0 for every d = 2..10 and 1 <= q <= d+2
    for d in range(2, 11):
        xs = [Fraction(m) for m in range(d + 3)]
        c_polys = {}
        for a in (1, 2):
            ys = [Fraction(sum((u ** d) + a * (u ** (d + 1)) for u in range(m + 1))) for m in range(d + 3)]
            c_polys[a] = lagrange_interpolate_coeffs(xs, ys)
        for q in range(1, d + 3):
            assert c_polys[1][q] != 0 or c_polys[2][q] != 0
    print("  [PASS] Section 6: Eulerian h_q^* positivity (d=2..8) & Lemma 6.2 prism-pyramid nonvanishing (d=2..10) verified.")


def main():
    test_h_blocks_and_perturb()
    test_single_unary_query()
    test_v_polytope_exact_4d_hull()
    test_ehrhart_transfers()
    print("\nALL VERIFICATION CHECKS FOR guards.tex PASSED.")


if __name__ == "__main__":
    main()
