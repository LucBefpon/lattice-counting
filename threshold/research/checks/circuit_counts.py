#!/usr/bin/env python3
"""Compare the entire circuit encoding with independently evaluated coin counts."""
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path
from math import prod

here = Path(__file__).resolve().parent
api = run_path(str(here.parent/'encode'/'three.py'))
count = run_path(str(here/'coin_threshold.py'))['count']
Circuit = api['Circuit']


def direct_values(enc,t):
    return count((enc.N,enc.b,enc.c), t)


def trial(c, rng, exhaustive):
    enc = api['compile_verifier'](c)
    E = 4*prod(enc.primes)+1
    first,last = enc.kappa,enc.kappa+(1<<c.free)
    expected = {}
    sizes = [0]*(last-first)
    accepted = {}
    for y in product((0,1),repeat=c.free):
        for z in product((0,1),repeat=c.witness):
            t = enc.amount(y,z)
            if t is not None:
                assert enc.decode(t)==(y,z)
                assert enc.T <= t < enc.T+enc.N and t not in expected
                level = enc.level(y)
                expected[t] = level
                sizes[level-first] += 1
                accepted[y,z] = t
    samples = set(range(enc.N)) if exhaustive else set()
    samples.update([0,1,2,3,enc.N//2,enc.N-2,enc.N-1])
    samples.update(t-enc.T for t in expected)
    samples.update(rng.randrange(enc.N) for _ in range(12))
    samples.update(E*(rng.randrange(enc.N//E)+1)-1 for _ in range(8))
    # Every binary residue assignment, including invalid gates and bad outputs.
    for bits in product((0,1),repeat=c.size):
        n0 = enc.N//E
        j = sum(x*(n0//p)*pow(n0//p,-1,p) for x,p in zip(bits,enc.primes))%n0
        samples.add(E*(j+1)-1)
    for x in sorted(samples):
        t = enc.T+x
        below,f,above = [direct_values(enc,t+i*enc.N) for i in (-1,0,1)]
        assert 4*below < 4*enc.H0-enc.V < 4*first
        assert 4*above > 4*enc.H0+enc.V > 4*last
        if t in expected:
            assert f == expected[t] and enc.decode(t) in accepted
        else:
            assert f >= last and enc.decode(t) is None
    print('Wires, N, full block, samples, sizes, largest coin bits',
          c.size,enc.N,exhaustive,len(samples),sizes,enc.c.bit_length(),flush=True)
    return 3*len(samples)


def example():
    # Signed single wave from the manuscript, using the original coin equation.
    N,b,c,T,H = 5,42559,80908,26631596368,20597453584
    rows = [[count((N,b,c),T+N*i+x)-H for x in range(5)] for i in (-1,0,1)]
    assert rows==[[-5,-6,-8,-9,-10],[3,1,0,-1,-2],[10,9,8,6,6]]
    print('Single-wave example',rows)


def main():
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled.')
    example()
    rng = Random(20261215)
    total = 0
    for c in (Circuit(0,0,(('zero',),),0),Circuit(0,0,(('one',),),0),
              Circuit(1,0,(('not',0),),1),Circuit(0,2,(),0),Circuit(1,1,(),1),
              Circuit(2,0,(),0),Circuit(1,1,(('or',0,1),),2),
              Circuit(2,0,(('nand',0,1),),2),Circuit(1,0,(('xor',0,0),),1),
              Circuit(1,2,(('and',0,1),('xor',3,2)),4),
              api['read'](here.parent/'encode'/'example.json')):
        total += trial(c,rng,c.size<=2)
    print('Actual coin counts across three blocks',total)


if __name__ == '__main__':
    main()
