#!/usr/bin/env python3
"""Independent exact denumerant tests for rational-triangle windows.

The primary check evaluates the weighted equation by summing the
two-weight formula of Popoviciu over the last coordinate. It never
enumerates a window via the triangle's own columns.
"""
from itertools import combinations, product
from math import gcd
from pathlib import Path
from random import Random
from runpy import run_path

triangle = run_path(str(Path(__file__).with_name("triangle_lookup.py")))
direct = triangle["direct"]
floors = triangle["floors"]


def three(a, b, c, t):
    """Count a*x+b*y+c*z=t via Popoviciu for each possible z."""
    if t < 0:
        return 0
    assert gcd(a, b) == 1
    n = 1+t//c
    total = n*t-c*n*(n-1)//2
    u, v = pow(a, -1, b), pow(b, -1, a)
    # sum_T [T/(ab) - {uT/b} - {vT/a} + 1]
    rat = total*(1-u*a-v*b)
    assert rat % (a*b) == 0
    return n+rat//(a*b)+floors(n, -u*c, u*t, b)+floors(n, -v*c, v*t, a)


def check_three(rng):
    count = 0
    for _ in range(1500):
        a, b, c = (rng.randint(2, 90) for _ in range(3))
        if gcd(a, b) != 1:
            continue
        t = rng.randint(0, 500)
        brute = sum((t-a*x-b*y) % c == 0 for x in range(1+t//a)
                    for y in range(1+(t-a*x)//b))
        assert three(a, b, c, t) == brute
        count += 1
    return count


def lift(values):
    data, K = direct(values)
    tab, m, a, b, c, R, T, L, M = data
    Q, d = b+c*R, c//(m*m)
    D0 = Q*(R-1)+d*M
    Dmax = D0+d*(m-2)
    P = pow(d, -1, Q)+4*(m+1)*Dmax*Q
    h = (P*d-1)//Q
    A, B = P*b+m*Q, P*R+Q
    N = P*D0+Q*(P-1)
    assert R*A-b*B == -Q
    assert all(gcd(i,j)==1 for i,j in combinations((Q,A,B),2))
    assert 1 < Q < B < A and A == m*B+P and 0 < P < B
    assert all((A-j*B) % Q != 0 for j in range(m+1))
    assert d == c*R*R-b*L > 0 and 4*d*m < Q
    for z, bit in enumerate(tab[:-1]):
        t = M+z
        D = D0+d*z
        rho = P-1-h*z
        assert 2*rho>P and D//Q == R-1
        assert P*D+Q*rho == N+z
        assert three(Q, b, R, D) == K+bit
        assert three(Q, A, B, N+z) == K+bit
        # One extra pair in reverse order checks distinct floor parametrization.
        if len(values) < 5:
            assert three(B, A, Q, N+z) == K+bit
        # The first and last admissible ordinates in a few columns.
        for i in (0, 1, R//2, R-2, R-1):
            low, high = (L*t-i+R-1)//R, c*(i+R*t)//b
            if low > high:
                continue
            for y in (low, high):
                x, u, v = R-1-i, R*y-L*t+i, c*(i+R*t)-b*y
                assert min(x, u, v) >= 0 and Q*x+b*u+R*v == D
                xp = P*x+rho-m*u-v
                assert xp >= 0 and Q*xp+A*u+B*v == N+z
                x1 = (xp+m*u+v-rho)//P
                i1 = R-1-x1
                y1, residue = divmod(u+L*t-i1, R)
                assert not residue and i1 == i and y1 == y
    return Q, A, B, N, K, m-1


def main():
    rng = Random(86912)
    print("Direct Popoviciu checks:", check_three(rng), flush=True)
    tested = entries = max_bits = 0
    for length in range(1, 7):
        for seq in product((-1, 0, 1), repeat=length):
            Q, A, B, N, K, results = lift(seq)
            tested += 1
            entries += results
            max_bits = max(max_bits, N.bit_length())
    print("Ternary lists, entries with padding:", tested, entries, flush=True)
    for n in (3, 8, 15, 40, 64):
        for _ in range(5):
            vals = [rng.randint(-10**7, 10**7) for _ in range(n)]
            Q, A, B, N, K, results = lift(vals)
            tested += 1
            entries += results
            max_bits = max(max_bits, N.bit_length())
    print("All lists, entries with padding, maximum first argument bits:",
          tested, entries, max_bits, flush=True)
    Q, A, B, N, K, _ = lift((1,-1))
    print("Example (1,-1), Q,A,B,N,K:", Q, A, B, N, K)
    print("PASS exact finite checks only")


if __name__ == "__main__":
    main()
