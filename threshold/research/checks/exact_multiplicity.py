#!/usr/bin/env python3
"""Independent checks of the exact three-coin score identity.

The actual counts use two Euclidean floor sums from the coin equation.
The model uses the chosen Bernoulli waves and computes the exact rational
correction.  Check both parities of the final quotient list, the two
exceptional endpoints, and repeated frequencies 0, 1, -1 modulo N.
"""

from fractions import Fraction as F
from math import gcd, lcm
from random import Random


def floor_sum(n, m, a, b):
    """Sum floor((ai+b)/m) for 0 <= i < n."""
    z = 0
    while n:
        u, a = divmod(a, m)
        v, b = divmod(b, m)
        z += u*n*(n-1)//2 + v*n
        n, b = divmod(a*n+b, m)
        a, m = m, a
    return z


def denumerant(coins, t):
    """Use the least residue of w in N*h+b*w+c*v=t."""
    if t < 0:
        return 0
    N, b, c = coins
    u = pow(b, -1, N)
    t0, r = t*u % N, c*u % N
    n = t//c + 1
    # Allowed w are t0-rv modulo N between 0 and floor((t-cv)/b).
    return n + floor_sum(n, N, -r, t0) + floor_sum(n, N*b, b*r-c, t-b*t0)


def validate_counts():
    runs = 0
    for N in range(2, 10):
        for b in range(2, 20):
            if gcd(N, b) != 1:
                continue
            for c in range(2, 12):
                coins = N, b, c
                dp = [1]+[0]*150
                for d in coins:
                    for t in range(d, len(dp)):
                        dp[t] += dp[t-d]
                for t, expected in enumerate(dp):
                    assert denumerant(coins, t) == expected
                    runs += 1
    return runs


def wave(N, r, x):
    """N² times the sampled Bernoulli difference."""
    u, v = x*r % N, (x+1)*r % N
    return v*(v-N)-u*(u-N)


def weights(N, terms, parity):
    """Form the coin values.  terms is a list of signed integral pairs."""
    assert N >= 5 and N % 2 and terms
    assert all(w for _, w in terms)
    K = 2*N*N
    V = 100*N*K*(1+sum(abs(w) for _, w in terms))
    q = [V*N, 1]
    selected = set()
    extra = set()
    d = 0

    def connect(r, need_extra):
        nonlocal d
        if need_extra:
            q.append((1-d) % N or N)
            d = 1
            extra.add(len(q))
        q.append((r-d) % N or N)
        d = r

    for r, w in terms:
        connect(r, ((-1)**(len(q)+1))*w < 0)
        selected.add(len(q))
        assert ((-1)**len(q))*w > 0
        q.append(K*abs(w))
    connect(N-2, (len(q)+1) % 2 != parity)
    ell = len(q)
    assert ell % 2 == parity

    p, a = 0, 1
    P, A = 0, 1
    for i, v in enumerate(q):
        if i in selected:
            assert p == 1
        if i in extra:
            assert (p, a) == (1, 1)
        p, a = a, (p+v*a) % N
        P, A = A, P+v*A
    assert (p, a) == (1, N-2)

    bs = [1]*(ell+2)
    for i in range(ell-1, -1, -1):
        bs[i] = q[i]*bs[i+1]+bs[i+2]
    b, a = bs[:2]
    assert b % N == N-1 and gcd(a, b) == 1
    assert b >= N*V and 0 < 2*N*a < b
    alpha = sum(F((-1)**i, bs[i]*bs[i+1]) for i in range(ell))
    assert abs(alpha) < 1 and alpha*b == (-1)**(ell-1)*P and A+P == b
    C = sum((-1)**i*q[i] for i in range(2, ell) if i not in selected)
    C += 2*sum((-1)**i for i in extra) + 3*(-1)**(ell-1)

    d0 = (pow(a*N, -1, b)*((b+1)//N)) % b
    assert 0 < d0 < b
    j = (C+alpha-F(N*N*d0, b))/(N*N)
    assert j.denominator == 1 and abs(j) <= ell+4, (N, C, ell, j)
    dstar = d0 + int(j)*b
    assert N*N*dstar == C*b+(-1)**(ell-1)*P
    L = V*b + N*dstar
    assert L % N == 0 and L > N*b and abs(L-V*b) <= 2*ell*b
    assert a*L % b == (b+1)//N
    c = 2*b-N*a
    T = c*(L-1)-N+1
    assert T % N == 3 % N
    assert all(gcd(i, j) == 1 for i, j in [(N, b), (N, c), (b, c)])
    H = (F(2,N)-F(a,b))*F(L*(L-1),2)-F(L,2*N)
    correction = F(b+1-L, 2*N*b)
    base = H-correction + L//N
    assert base.denominator == 1
    return (N, b, c), T, int(base), V, int(j), ell


def check(N, terms, parity, target=None, expected=None):
    coins, T, base, V, j, ell = weights(N, terms, parity)
    xs = []
    for x in range(N):
        gain = sum(w*wave(N, r, x) for r, w in terms)
        predicted = base-gain+int(x == (N-1 if parity else 0))
        actual = denumerant(coins, T+x)
        assert predicted == actual, (N, x, parity, j, ell, predicted-actual)
        assert abs(actual-base) < V//8
        assert denumerant(coins, T+x-N) < base-V//4
        assert denumerant(coins, T+x+N) > base+V//4
        if target is not None and actual == base-target:
            xs.append(x)
    if target is not None:
        assert abs(target) < V//4
        assert xs == expected, (xs, expected)
    return coins[1].bit_length(), j


def encode(tables, goal):
    """Interpolate cyclic differences on x=-1 modulo E."""
    N0 = lcm(*(len(row) for row in tables))
    E = 4*N0+1
    N = N0*E
    mean = sum(F(sum(row),len(row)) for row in tables)
    P = sum(max(row) for row in tables)
    coeff = {}
    for row in tables:
        q = len(row)
        for h, t in enumerate(row):
            c = F(q*(row[h-1]+row[(h+1)%q]-2*t),2)
            e = (E*h+q-1)//q
            a = e-F(E*h,q)
            for i, theta in enumerate(((a+1)*(a+2)/2,-a*(a+2),a*(a+1)/2)):
                r = (N//q + (e+i)*(N//E)) % N
                coeff[r] = coeff.get(r, F(0))+theta*c
    J = 2+P+int(sum(abs(d) for d in coeff.values()))
    coeff[N//E] = coeff.get(N//E, F(0))+J*E*E
    U = lcm(mean.denominator, *(d.denominator for d in coeff.values()))
    terms = [(r,int(w*U)) for r,w in sorted(coeff.items()) if w]
    goal_wave = N*N*U*(goal+J*(E-1)-mean)
    assert goal_wave.denominator == 1
    winners = [E*(j+1)-1 for j in range(N0)
               if sum(t[j % len(t)] for t in tables) == goal]
    return N, terms, int(goal_wave), winners


def main():
    print("Three-coin counts checked by dynamic programming",validate_counts(),flush=True)
    rng = Random(934)
    runs, amounts, largest = 0,0,0
    shifts = set()
    for N in (5,7,9,15,33,55):
        for parity in (0,1):
            for it in range(8):
                terms = [(r,rng.choice((-4,-1,1,2))) for r in (0,1,N-1,1)]
                terms += [(rng.randrange(N),rng.choice((-1,1))) for _ in range(it)]
                bits, shift = check(N, terms, parity)
                runs += 1
                amounts += 3*N
                shifts.add(shift)
                largest = max(largest, bits)
    print("Signed wave instances",runs,"amounts",amounts,"shifts",sorted(shifts),flush=True)
    samples = [
        ([[0,1,0]],1),
        ([[1,1,1]],1),
        ([[1,2,4,3,2]],2),
        ([[1,1,0],[1,1,0,0,0]],2),
        ([[1,1,0],[1,1,0,0,0],[1 if j in (0,1,6) else 0 for j in range(15)]],3),
        ([[0,0,0],[0,1,1,1,0]],2)
    ]
    for tables, goal in samples:
        N, terms, target, winners = encode(tables, goal)
        bits, shift = check(N, terms, 0, target, winners)
        print("Modulus",N,"exact multiplicity hits",len(winners),"shift",shift,"b bits",bits,flush=True)
        largest = max(largest, bits)
        amounts += 3*N
    print("Total adjacent or central coin amounts",amounts,"maximum b bit length",largest)


if __name__ == "__main__":
    main()
