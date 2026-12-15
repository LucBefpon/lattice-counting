#!/usr/bin/env python3
"""Direct restricted-partition counts, exponential blocks and the score decoder.

Small triples are also checked by dynamic programming. The large examples
evaluate only the three original coin values and the amount, by a two-slope
sum of integer floors. No approximation to a Dedekind sum is used.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm, prod
from random import Random


def floors(n, modulus, slope, offset):
    """Sum floor((slope*i+offset)/modulus) for 0 <= i < n."""
    assert modulus > 0 and n >= 0
    result = 0
    while True:
        s, slope = divmod(slope, modulus)
        q, offset = divmod(offset, modulus)
        result += s*n*(n-1)//2 + q*n
        n, offset = divmod(slope*n+offset, modulus)
        if n == 0:
            return result
        slope, modulus = modulus, slope


def count(coins, t):
    """Sum over all allowed values of the last variable."""
    if t < 0:
        return 0
    N,b,c = coins
    i = (pow(b,-1,N)*t) % N
    r = (pow(b,-1,N)*c) % N
    n = t//c + 1
    return n + floors(n,N*b,r*b-c,t-b*i) + floors(n,N,-r,i)


def direct_checks():
    runs = 0
    rng = Random(6371885)
    for n in range(2,19):
        for b in range(1,40):
            if gcd(n,b) != 1:
                continue
            a = [n,b,rng.randint(1,100)]
            dp = [1]+[0]*380
            for v in a:
                for j in range(v,len(dp)):
                    dp[j] += dp[j-v]
            for j,d in enumerate(dp):
                assert d == count(a,j)
                runs += 1
    return runs


def waves(tables, N0):
    E = 4*N0+1
    N = E*N0
    ds = {}
    mean = F(0)
    P = 0
    for table in tables:
        q = len(table)
        assert N0 % q == 0 and min(table) >= 0
        P += max(table)
        mean += F(sum(table),q)
        for j,f in enumerate(table):
            w = F(q*(table[j-1]+table[(j+1)%q]-2*f),2)
            e = (E*j+q-1)//q
            x = e-F(E*j,q)
            row = [(x+1)*(x+2)/2, -x*(x+2), x*(x+1)/2]
            assert sum(row) == 1
            for l,c in enumerate(row):
                r = (N//q + (e+l)*(N//E)) % N
                ds[r] = ds.get(r,0)+w*c
    J = P+2+int(sum(abs(w) for w in ds.values()))
    ds[N//E] = ds.get(N//E,0)+J*E**2
    U = lcm(*(w.denominator for w in ds.values()))
    return E,N,J*(E-1)-mean,U,[(r,int(U*w)) for r,w in sorted(ds.items()) if w]


def triple(tables,N0,goal):
    E,N,C0,U,terms = waves(tables,N0)
    q = [None,1]
    prev,now = 0,1

    def bridge(target):
        nonlocal prev,now
        val = (target-prev)%N or N
        assert now == 1
        q.append(val)
        prev,now = now,(val*now+prev)%N

    selected = []
    for r,w in terms:
        if ((len(q)+1)%2 == 0) != (w>0):
            bridge(1)
        bridge(r)
        assert (prev,now)==(1,r) and (-1)**len(q)*w>0
        selected.append((len(q),abs(w)))
        q.append(None)
        prev,now = now,prev
    bridge(N-2)
    assert (prev,now) == (1,N-2)
    K = 10000*N*(len(q)+1)
    assert C0 >= 0 and goal >= 1
    W = sum(abs(w) for _,w in terms) + U*(1+goal+(int(C0)+1))
    V = 100*N*(1+K*W)
    q[0] = V*N
    for i,w in selected:
        q[i] = K*w
    a=b=1
    for u in reversed(q):
        a,b = b,a+b*u
    assert b%N == N-1 and b >= V*N and 2*N*a < b
    c = 2*b-N*a
    assert b<c<2*b and all(gcd(i,j)==1 for i,j in [(N,b),(N,c),(b,c)])
    d = (pow(a*N,-1,b)*(b//N)) % b
    L = V*b+N*d
    assert 0<d<b and L%N==0
    G = F(K*U,2)
    H = (F(2,N)-F(a,b))*F(L*(L-1),2)-F(L,2*N)
    cap = H+F(V,2*N)-G*C0+(L//N)-G*(goal-F(1,2))
    k = cap.numerator//cap.denominator+1
    T = c*(L-1)-N+1
    assert k > 1 and T%N == 3%N
    return (N,b,c),T,k,E


def check(tables,N0,goal):
    weights,T,k,E = triple(tables,N0,goal)
    N,b,c = weights
    success = []
    for z in range(N):
        v = sum(tab[z%len(tab)] for tab in tables)
        expected = z%E==E-1 and v>=goal
        t=T+z
        f = count(weights,t)
        assert (f<k) == expected,(z,v,goal,f<k)
        assert count(weights,t-N)<k<=count(weights,t+N)
        if f<k:
            success.append(z)
    winners = [E*(i+1)-1 for i in range(N0) if sum(tab[i%len(tab)] for tab in tables)>=goal]
    assert success==winners
    return N,len(winners),b.bit_length()


def rank_tests():
    # Each large group modulus is represented by small prime components.
    ps = [p for p in range(5,1000,2) if all(p%i for i in range(2,int(p**.5)+1))]
    runs=0
    for n in range(1,13):
        groups = [prod(ps[i*6:i*6+6]) for i in range(n)]
        N0 = prod(groups)
        assert min(groups) > n*2**(n+1)
        r = [(N0//g)*(g//(1<<i)) for i,g in enumerate(groups,1)]
        previous=-1
        for bits in product([0,1],repeat=n):
            j=sum(b*x for b,x in zip(bits,r))
            code=sum(b<<(n-1-i) for i,b in enumerate(bits))
            assert previous < j < N0
            assert (j*(1<<n)+N0-1)//N0==code
            for p,x,b in zip(groups,r,bits):
                assert j%p == b*(x%p) and x%p!=0
            previous=j
            runs+=1
    return runs


def main():
    print('Direct three-coin counts checked against dynamic programming',direct_checks(),flush=True)
    print('CRT ordering and rank decoding',rank_tests(),flush=True)
    cases=[([[0,1,0]],3,1), ([[1,1,1]],3,1), ([[0,0,0]],3,1),
           ([[0,1,4,1,3]],5,2), ([[0,2,1],[1,0,1,0,2]],15,3),
           ([[1,1,0],[1,1,0,0,0]],15,2)]
    size=winners=largest=0
    for tables,N0,goal in cases:
        N,n,bits=check(tables,N0,goal)
        size+=N
        winners+=n
        largest=max(largest,bits)
        print('N, deficient in central block, bit length of b',N,n,bits,flush=True)
    print('Preceding, central and following blocks checked at',3*size,'amounts')
    print('Successful residues',winners,'maximum b bits',largest)


if __name__ == '__main__':
    main()
