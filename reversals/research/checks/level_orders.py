#!/usr/bin/env python3
"""Independent exact-level reversal check by merging sorted progressions.

In residue r modulo a, f(t) is the number of nonnegative pairs with
s=bu+cv congruent to r and s<=t. Thus the last amount with exactly k
representations, if any in that class, is its (k+1)-st s minus a. For
k>0 discard ties between the k-th and (k+1)-st entries. All arithmetic
is independent of dynamic programming or a formula for three-coin counts.
"""
from heapq import heappop, heappush
from itertools import combinations
from math import gcd


def maxima(a,b,c,K):
    target = K+2
    pending = a*target
    hits = [[] for _ in range(a)]
    queue = [(0,True)]
    while pending:
        s,start = heappop(queue)
        row = hits[s%a]
        if len(row) < target:
            row.append(s)
            pending -= 1
        heappush(queue, (s+b,False))
        if start:
            heappush(queue, (s+c,True))
    return [max((row[k]-a for row in hits
                 if row[k]>=a and (not k or row[k-1]<row[k])),default=None)
            for k in range(K+2)]


def verify(K,minimal,expected):
    triples = 0
    result = []
    for a,b,c in combinations(range(2,2*K+2),3):
        if gcd(a,b)!=1 or gcd(a,c)!=1 or gcd(b,c)!=1:
            continue
        if minimal and b*((c*pow(b,-1,a))%a)<=c:
            continue
        triples += 1
        values = maxima(a,b,c,K)
        for i,(x,y) in enumerate(zip(values,values[1:])):
            if x is not None and y is not None and x>y:
                result.append(((a,b,c),i,x,y))
    assert [(abc,i) for abc,i,x,y in result]==expected,result
    print('Pairwise coprime, minimal required, triples, k bound',minimal,triples,K,flush=True)
    for record in result:
        print('Strict reversal',record,flush=True)


def main():
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    assert maxima(8,9,15,14)[-2:]==[172,169]
    verify(14,False,[((3,5,8),14)])
    verify(29,True,[((3,7,11),29),((4,9,11),29),((5,9,16),29)])


if __name__=='__main__':
    main()
