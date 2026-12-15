#!/usr/bin/env python3
"""Certified finite exhaustion for the first reversals in a coin triple.

Compute exact counts by unrestricted coin-change dynamic programming.  A
complete final block of a successive amounts above K+1 certifies the tail
in all residue classes modulo the first coin.  The search does not skip
triples by any estimate on the size of their first reversal within the box.
"""
from hashlib import sha256
from itertools import combinations
from math import gcd


def table(coins, high):
    counts = [1]+[0]*high
    for coin in coins:
        for t in range(coin, high+1):
            counts[t] += counts[t-coin]
    return counts


def last_amounts(coins, K):
    a, b, c = coins
    end = b*c
    data = table(coins, end)
    while min(data[-a:]) <= K+1:
        end *= 2
        data = table(coins, end)
    assert all(data[end-i] > K+1 for i in range(a))
    last = [-1]*(K+2)
    for t, v in enumerate(data):
        if v <= K+1:
            last[v] = t
    return last, data


def swaps(last):
    return [(k, t, u) for k, (t, u) in enumerate(zip(last, last[1:]))
            if t > u >= 0]


def reflection(a, b, c, counts):
    # For each u in [0,c], enumerate the allowed v progression in [0,b].
    inv = pow(c, -1, a)
    size = sum(1+(b-(((c-u)*b*inv) % a))//a for u in range(c+1))
    assert size >= c+1
    assert size == 2*counts[b*c-a]+2


def check(bound, irredundant):
    digest = sha256()
    hits = []
    absent = []
    triples = amounts = max_end = 0
    for coins in combinations(range(2, 2*bound+2), 3):
        a, b, c = coins
        if gcd(a, b) > 1 or gcd(a, c) > 1 or gcd(b, c) > 1:
            continue
        if irredundant and any((c-j*b) % a == 0 for j in range(c//b+1)):
            continue
        maxima, values = last_amounts(coins, bound)
        reflection(a, b, c, values)
        attained = [v for v in maxima[:bound+1] if v >= 0]
        assert all(t < u for t, u in zip(attained, attained[1:]))
        absent.extend((coins, i) for i, v in enumerate(maxima[:bound+1]) if v < 0)
        triples += 1
        amounts += len(values)
        max_end = max(max_end, len(values)-1)
        for k, t, u in swaps(maxima):
            assert any((t+a-b*c-j*c) % b == 0
                       for j in range((t+a-b*c)//c+1))
            assert values[b*c-a] <= k and c <= 2*k+1
            hits.append((coins, k, t, u))
        # Each line includes the verified final block and the maxima vector.
        entry = (coins, len(values)-1, values[-a:], maxima)
        digest.update((repr(entry)+"\n").encode("ascii"))
    print("Level bound", bound, "irredundancy required", irredundant, flush=True)
    print("Triples", triples, "amounts", amounts, "largest endpoint", max_end, flush=True)
    print("Final blocks and exact maxima SHA-256", digest.hexdigest())
    expected = [((3,4,5),24)] if irredundant else [((2,3,5),10),((3,4,7),14)]
    assert absent == expected
    print("Missing levels through bound", absent)
    print("Strict order on attained levels through bound verified")
    for hit in hits:
        print("Reversal", *hit)
    return triples, hits


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    witness, _ = last_amounts((8, 9, 15), 14)
    assert swaps(witness) == [(14, 172, 169)]
    print("Shallit–Stankewicz witness maxima", witness)
    assert check(14, False) == (1016, [((3, 5, 8), 14, 52, 51)])
    assert check(29, True) == (7189, [
        ((3, 7, 11), 29, 107, 105),
        ((4, 9, 11), 29, 142, 141),
        ((5, 9, 16), 29, 193, 192)])


if __name__ == "__main__":
    main()
