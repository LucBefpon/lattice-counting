#!/usr/bin/env python3
"""Exact tests for arbitrary Ehrhart windows in a rational triangle.

The geometric checks determine the integer column range *from the three
input inequalities*, then sum the two floors without a cyclic lookup.
The smallest cases also enumerate every column independently.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd
from random import Random


def ceil_div(a, b):
    return -((-a)//b)


def floors(n, a, b, q):
    """Sum floor((a*i+b)/q), i=0,...,n-1 by Euclidean transposition."""
    assert n >= 0 and q > 0
    total = 0
    while True:
        x, a = divmod(a, q)
        y, b = divmod(b, q)
        total += x*n*(n-1)//2+y*n
        n, b = divmod(a*n+b, q)
        if n == 0:
            return total
        a, q = q, a


def direct(values):
    """Build T from the forward recurrence in Section 2 of the preprint."""
    m = max(5, len(values)+3)
    tab = list(values)+[-1]+[0]*(m-len(values)-1)
    q = 1+2*max(map(abs, tab))
    p, d, r, e = 1, 0, 0, 1
    p0 = p1 = 0
    for j in range(m):
        w = m*(q+tab[(-j-1) % m]-tab[-j % m])
        assert w >= m and p*e-r*d == 1
        r, e = r+w*p, e+w*d
        assert p*e-r*d == 1 and r >= m*e >= m
        for z in (0, 1):
            A, Arem = divmod((p-1)*z+d-j, m)
            Y, Yrem = divmod(r*z+e-1, m)
            assert not Arem and not Yrem
            term = w*A*(A+1)//2+Y*(Y-1)//2
            if z:
                p1 += term
            else:
                p0 += term
        p, d = p+r, d+e
        assert p >= m*d+1
    b, a, c = p, d, r
    assert b*e-a*c == 1 and c % (m*m) == 0
    R, T, L = (b-1)//m, a//m, c*(b-2)//(m*m)
    M = 3*b-a-m
    assert 2*b < M < 3*b and (R*M-T-1) % b == 0
    E = p1-p0+c//m-tab[0]
    K = R-L*M+R*c*((R*M-T-1)//b)+E
    assert K > 0
    return (tab, m, a, b, c, R, T, L, M), K


def test_direct(values, literal_cut=0):
    data, K = direct(values)
    tab, m, a, b, c, R, T, L, M = data
    # Check the translation vector as written, including the integral shear.
    alpha = -F(c, m*b*(b-1))/(F(1, R)+F(c, b))
    beta = (L-alpha)/R
    assert beta-alpha*F(c, b) == F(c*R, b)
    assert beta/alpha == -((b-2)*c+m*(b-1))
    assert alpha == -F(c//(m*m), c*R+b)
    assert gcd(c//(m*m), c*R+b) == 1
    literal = R <= literal_cut
    for z in range(m-1):
        answer = count_triangle(data, M+z, literal=literal)
        assert answer == K+tab[z], (values, z, answer, K, tab[z])
        # The translated triangle has the same two sloping rows and this cap.
        assert R-1 < F(2*R-1, 2)+z*alpha < R
        assert (M+z)*alpha > -1
        block = floors(R, c, c*(T+R*z+1), b)
        if z == 0:
            E = block-tab[0]
        assert block == L*z+E+tab[z]
    return m-1, R*(m-1)*literal, b.bit_length(), K


def encode(values):
    h = [0]
    for x in values:
        h.append(h[-1]+x)
    while len(h) < 4:
        h.append(0)
    h.append(-sum(h))
    m = len(h)
    delta = [m*(2*h[-j % m]-h[(1-j) % m]-h[(-1-j) % m])
             for j in range(m)]
    C = m-min(delta)
    a = b = d = 1
    c = 0
    for change in reversed(delta):
        # Multiply by the pair of continued-fraction matrices as one step.
        a, b = a+b, b+(C+change)*(a+b)
        d, c = d+c, c+(C+change)*(d+c)
    assert a*c+1 == b*d and c % (m*m) == 0
    assert a % m == b % m == 1 and b > m*a and 0 < c < b
    R, T, L = (b-1)//m, (a-1)//m, c*(b-2)//(m*m)
    M = 3*b+1-a-m
    assert 2*b < M < 3*b and (R*M-T-1) % b == 0
    return h, m, a, b, c, R, T, L, M


def check_identity(data):
    h, m, a, b, c, R, T, L, M = data
    prev = floors(T, c, c, b)
    raw = []
    for z in range(m-1):
        t = T+R*z
        s = floors(t, c, c, b)
        B = F((z+1)**2-1, m*m)-F(z, m)
        correction = (F(1, 2)-F(1, m*b))*(t-T)-F(c, 2*b)*(t*(t+1)-T*(T+1)-B)
        assert h[z]-h[0] == s-prev+correction
        raw.append(s-h[z])
    assert all(raw[z+2]-2*raw[z+1]+raw[z] == L for z in range(m-3))


def aligned_large(data):
    """Alternative triangle with the right side cut out by the sloping lines."""
    _, m, a, b, c, R, T, L, M = data
    step = R*b
    t0 = R*((T+1)*pow(R*R, -1, b) % b)
    delta = F(c, m*b*(b-1))
    lower = 100*m*R*R*ceil_div(delta.denominator, delta.numerator)
    t0 += step*(1+lower//step)
    assert t0 % R == 0 and (R*t0-T-1) % b == 0
    h = round(delta*t0/F(2*R-1, 2)+F(1, R)+F(c, b))
    return t0, h


def count_triangle(data, t, alt=None, literal=False):
    """Exact column count from either three-row triangle at scale t."""
    _, m, a, b, c, R, T, L, M = data
    # All ordinates satisfy b*y <= c*(j+R*t), R*y >= L*t+U*j.
    # The remaining row is 2*M*j <= (2*R-1)*t, or j>=0 for the alternative.
    U = -1 if alt is None else alt*R-1
    # Nonempty real columns satisfy (b*U-c*R)*j <= (c*R*R-b*L)*t.
    tilt = b*U-c*R
    scale = c*R*R-b*L
    assert scale > 0
    if alt is None:
        assert tilt < 0
        lo = ceil_div(-scale*t, -tilt)
        hi = (2*R-1)*t//(2*M)
    else:
        assert tilt > 0
        lo, hi = 0, scale*t//tilt
    assert (lo, hi) == (0, R-1), (lo, hi, R, m)
    n = hi-lo+1
    answer = (n+floors(n, c, c*(lo+R*t), b)
              + floors(n, -U, -L*t-U*lo, R))
    if literal:
        enumerated = 0
        for j in range(lo-1, hi+2):
            bottom = ceil_div(L*t+U*j, R)
            top = c*(j+R*t)//b
            if (alt is None and 2*M*j <= (2*R-1)*t) or (alt is not None and j >= 0):
                enumerated += max(0, top-bottom+1)
        assert enumerated == answer
    return answer


def test_values(values, literal_cut=0):
    data = encode(values)
    _, m, a, b, c, R, T, L, M = data
    check_identity(data)
    M2, shift = aligned_large(data)
    first = second = None
    literal = R <= literal_cut
    for z, value in enumerate(values):
        x = count_triangle(data, M+z, literal=literal)
        y = count_triangle(data, M2+z, alt=shift, literal=literal)
        if first is None:
            first, second = x-value, y-value
        assert (x-value, y-value) == (first, second)
    return len(values), 2*R*len(values)*literal, b.bit_length(), first


def graph_check(n, k, mask, use_direct):
    values = [0]*(n*n)
    for idx, (i, j) in enumerate(combinations(range(n), 2)):
        values[n*i+j] = (mask >> idx) & 1
    data = direct(values)[0] if use_direct else encode(values)
    _, m, a, b, c, R, T, L, M = data
    P = n**k+1
    K = count_triangle(data, M)-values[0]
    J = P+(-K) % P
    counts = []
    for z, bit in enumerate(values):
        t = M+z
        x = R+floors(R, c, c*R*t, b)+floors(R, 1, J-L*t, R)
        assert x == bit+K+J and x % P == bit
        counts.append(x)
    pairs = list(combinations(range(k), 2))
    actual = 0
    for tup in product(range(n), repeat=k):
        w = 1
        for i, j in pairs:
            w = w*counts[tup[i]*n+tup[j]] % P
        actual = (actual+w) % P
    expected = sum(all(values[n*i+j] for i, j in combinations(tup, 2))
                   for tup in combinations(range(n), k))
    assert actual == expected
    return n**k


def main():
    rng = Random(7182818)
    for _ in range(3000):
        n, q = rng.randrange(80), rng.randint(1, 140)
        a, b = rng.randint(-800, 800), rng.randint(-800, 800)
        assert floors(n, a, b, q) == sum((a*i+b)//q for i in range(n))
    print("Signed floor-sum enumeration:", 3000, flush=True)
    cases = entries = literal = maxbits = 0
    forward_entries = forward_literal = forward_bits = 0
    for length in range(1, 7):
        for vals in product((-1, 0, 1), repeat=length):
            e, d, bits, _ = test_values(vals, 200000 if length <= 3 else 0)
            cases += 1
            entries += e
            literal += d
            maxbits = max(maxbits, bits)
            e, d, bits, _ = test_direct(vals, 500000 if length <= 2 else 0)
            forward_entries += e
            forward_literal += d
            forward_bits = max(forward_bits, bits)
    print("All ternary sequences of lengths 1–6:", cases, entries, "two triangle models",
          literal, "literal columns", flush=True)
    for length in (4, 7, 12, 24, 50, 100):
        for _ in range(8):
            vals = [rng.randint(-10**6, 10**6) for _ in range(length)]
            e, d, bits, _ = test_values(vals)
            cases += 1
            entries += e
            maxbits = max(maxbits, bits)
            e, d, bits, _ = test_direct(vals)
            forward_entries += e
            forward_literal += d
            forward_bits = max(forward_bits, bits)
    print("All sequences and entries:", cases, entries, "largest b in bits:", maxbits, flush=True)
    print("Uniform forward recurrence, entries including padding:", forward_entries,
          "literal columns:", forward_literal, "largest b in bits:", forward_bits, flush=True)
    graphs = sizes = tuples = 0
    for n in range(2, 6):
        e = n*(n-1)//2
        for mask in (range(1 << e) if n < 5 else [0, (1 << e)-1]+[rng.getrandbits(e) for _ in range(12)]):
            graphs += 1
            for k in range(2, min(n, 4)+1):
                tuples += graph_check(n, k, mask, True)
                graph_check(n, k, mask, False)
                sizes += 1
    print("Graph inputs, graph-size cases, label tuples per model:", graphs, sizes, tuples)
    values = (2, 0, 1)
    data, K = direct(values)
    h, m, a, b, c, R, T, L, M = data
    print("Forward example [2,0,1]", "m,a,b,c,R,T,L,M,K =", m, a, b, c, R, T, L, M, K,
          "values =", [count_triangle(data, M+i) for i in range(3)])
    print("PASS exact finite checks only")


if __name__ == "__main__":
    main()
