#!/usr/bin/env python3
"""Map a Boolean verifier to three coin values, as in threshold.tex.

Usage
    python3 -I -B research/encode/three.py research/encode/example.json
    python3 -I -B research/encode/three.py research/encode/example.json --emit

Gates are in topological order. The first variables are the free input bits,
then the witness bits, then one variable per gate. All wire numbers start at
zero. Integers of unbounded bit length in the export use hexadecimal strings.
Only the Python standard library is required. As usual the size of a circuit
counts its input wires, even if some are unused.
"""
import argparse
from dataclasses import dataclass
from math import gcd, isqrt, prod
from pathlib import Path
import json


OPS = {'not': (1, lambda a: 1-a),
       'and': (2, lambda a, b: a & b),
       'or': (2, lambda a, b: a | b),
       'xor': (2, lambda a, b: a ^ b),
       'nand': (2, lambda a, b: 1-(a & b)),
       'zero': (0, lambda: 0), 'one': (0, lambda: 1)}


def check(test, why):
    if not test:
        raise ValueError(why)


def prime_list(size):
    """Smallest size odd primes. Trial division suffices for this reduction."""
    out = []
    p = 3
    while len(out) < size:
        if all(p % i != 0 for i in range(3, isqrt(p)+1, 2)):
            out.append(p)
        p += 2
    return tuple(out)


def wire(i, limit):
    return type(i) is int and 0 <= i < limit


@dataclass(frozen=True)
class Circuit:
    free: int
    witness: int
    gates: tuple
    output: int

    def __post_init__(self):
        check(all(type(x) is int and x >= 0 for x in (self.free, self.witness)),
              'Input and witness lengths must be nonnegative integers')
        for i, gate in enumerate(self.gates, self.free+self.witness):
            check(gate and gate[0] in OPS, 'Unsupported gate')
            check(len(gate)-1 == OPS[gate[0]][0], 'Wrong gate arity')
            check(all(wire(j, i) for j in gate[1:]), 'Invalid input wire')
        check(wire(self.output, self.size), 'Invalid output wire')

    @property
    def size(self):
        return self.free + self.witness + len(self.gates)

    def evaluate(self, y, z):
        check(len(y)==self.free and len(z)==self.witness, 'Arity mismatch')
        bits = [*y, *z]
        check(all(b in (0,1) for b in bits), 'Expected bits')
        for name, *args in self.gates:
            bits.append(OPS[name][1](*(bits[i] for i in args)))
        return tuple(bits)


def tables(circuit, primes):
    """Represent each predicate on at most three prime factors."""
    for p in primes:
        yield [1,1]+[0]*(p-2)
    for i, gate in enumerate(circuit.gates, circuit.free+circuit.witness):
        op, *args = gate
        indices = set([i,*args])
        period = prod(primes[h] for h in indices)
        def test(j):
            values = [j % primes[h] for h in args]
            return int(all(v <= 1 for v in values) and
                       j % primes[i] == OPS[op][1](*values))
        yield [test(j) for j in range(period)]
    p = primes[circuit.output]
    yield [0,1]+[0]*(p-2)


def score(data, n0):
    """Integer numerator form of the exact three-sample interpolation."""
    E = 4*n0+1
    n = n0*E
    # All denominators divide 4*n0, since a local period divides n0.
    U = 4*n0
    total, mean, coeff = 0, 0, {}
    for row in data:
        period = len(row)
        check(n0 % period == 0, 'Unexpected table period')
        total += 1
        mean += sum(row)*(U//period)
        for j, value in enumerate(row):
            diff = row[j-1]-2*value+row[(j+1)%period]
            if not diff:
                continue
            e = (E*j+period-1)//period
            h = e*period-E*j
            weights = ((h+period)*(h+2*period), -2*h*(h+2*period), h*(h+period))
            for i, w in enumerate(weights):
                r = (n//period + (e+i)*n0) % n
                coeff[r] = coeff.get(r,0) + diff*(n0//period)*w
    J = 1+total+(sum(map(abs,coeff.values()))+U-1)//U
    offset = U*J*(E-1)-mean
    coeff[n0] = coeff.get(n0,0)+U*J*E**2
    terms = [(r,2*n*n*w) for r,w in sorted(coeff.items()) if w]
    return n, U, total, offset, terms


def continuants(n, terms, slack):
    """Construct the even quotient list and remove the residual slope."""
    V = 100*n*(len(terms)+2+slack+sum(abs(q) for _,q in terms))
    qs, C = [V*n, 1], -3
    last = 0
    def connect(r, parity):
        nonlocal last,C
        if (len(qs)+1)%2 != parity:
            q = (1-last)%n or n
            C += (-1)**len(qs) * (q-2)
            qs.append(q)
            last = 1
        q = (r-last)%n or n
        C += (-1)**len(qs)*q
        qs.append(q)
        last = r
    for r,q in terms:
        check(q and q*r%n==0, 'Invalid signed quotient')
        connect(r, int(q < 0))
        qs.append(abs(q))
    connect(n-2, 0)
    u,v = 0,1
    for q in qs:
        u,v = v,u+q*v
    a,b = 1,1
    for q in reversed(qs):
        a,b = b,a+q*b
    check(b == u+v and b%n == n-1 and u%n == 1, 'Continuant mismatch')
    d, rem = divmod(b*C-u, n*n)
    length = V*b+n*d
    check(rem==0 and a*length%b==(b+1)//n and length>n*b and length%n==0,
          'Invalid phase or length')
    return a,b,length,V,len(qs)


@dataclass(frozen=True)
class Encoding:
    circuit: Circuit
    primes: tuple
    N: int
    b: int
    c: int
    T: int
    kappa: int
    a: int
    L: int
    H0: int
    V: int
    quotients: int

    def level(self, y):
        check(len(y)==self.circuit.free and all(b in (0,1) for b in y), 'Invalid input')
        return self.kappa + sum(b << (len(y)-1-i) for i,b in enumerate(y))

    def amount(self, y, z):
        """Encode an accepted input and witness, or return None on rejection."""
        bits = self.circuit.evaluate(y,z)
        if not bits[self.circuit.output]:
            return None
        n0 = prod(self.primes)
        j = 0
        for p,bit in zip(self.primes,bits):
            m = n0//p
            j += bit*m*pow(m,-1,p)
        return self.T+(4*n0+1)*(j%n0+1)-1

    def decode(self, t):
        """Decode an amount in the designated levels, or return None."""
        x = t-self.T
        if not (0 <= x < self.N and (x+1) % (4*prod(self.primes)+1) == 0):
            return None
        bits = tuple(x%p for p in self.primes)
        if max(bits)>1:
            return None
        c = self.circuit
        y, z = bits[:c.free], bits[c.free:c.free+c.witness]
        return (y,z) if bits[c.output] and c.evaluate(y,z)==bits else None

    def info(self, emit=False):
        names = ('N','b','c','T','kappa','a','L','H0','V')
        result = {'primes': self.primes, 'quotients': self.quotients}
        result['hex' if emit else 'bit_lengths'] = {
            name: hex(getattr(self, name)) if emit else getattr(self, name).bit_length()
            for name in names}
        return result


def compile_verifier(circuit):
    primes = prime_list(circuit.size)
    n,U,P,offset,terms = score(tables(circuit,primes), prod(primes))
    shift = 0
    for i,p in enumerate(primes[:circuit.free]):
        weight = 1 << (circuit.free-i-1)
        terms.append((n//p, -weight*p*p))
        shift += weight*((p-1)//2)
    slack = 1+n*n*U*((abs(offset)+U-1)//U+P+1)+shift+(1 << circuit.free)
    a,b,L,V,ell = continuants(n, terms, slack)
    c = 2*b-n*a
    check(n < b < c < 2*b and gcd(n,b)==gcd(b,c)==gcd(n,c)==1,
          'Invalid coin system')
    T = c*(L-1)-n+1
    H0, rem = divmod(c*L*(L-1) + b*L - b - 1 + L, 2*n*b)
    check(not rem and H0>V, 'Invalid normalization')
    kappa = H0-n*n*(offset+U*P)-shift
    check(4*(H0-kappa)<V and 4*(kappa+(1<<circuit.free)-H0)<V,
          'Target interval outside margin')
    return Encoding(circuit, primes, n, b, c, T, kappa, a, L, H0, V, ell)


def read(path):
    data = json.loads(Path(path).read_text())
    return Circuit(data['free'],data['witness'],tuple(map(tuple,data['gates'])),data['output'])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('circuit')
    parser.add_argument('--emit', action='store_true', help='output the complete integers in hex')
    args = parser.parse_args()
    print(json.dumps(compile_verifier(read(args.circuit)).info(args.emit),indent=2))
