#!/usr/bin/env python3
"""Independent reproducible verification of the sparse O(v^2 log(v + 2)) bound,
exact agreement with three.py, large-prime sparse test, and Lean bound cross-checks.
"""
from itertools import product
from math import gcd, prod
from pathlib import Path
from random import Random
from runpy import run_path
import sys

RESEARCH = Path(__file__).resolve().parent.parent
three = run_path(str(RESEARCH / "encode/three.py"))
coin_count = run_path(str(RESEARCH / "checks/coin_threshold.py"))["count"]
Circuit = three["Circuit"]
OPS = three["OPS"]


def bit_len(n: int) -> int:
    return 1 if n == 0 else n.bit_length()


def crt_value(residues: list[tuple[int, int]]) -> int:
    """Solve x ≡ r_i (mod m_i) for pairwise coprime m_i."""
    M = prod(m for _, m in residues)
    x = 0
    for r, m in residues:
        Mi = M // m
        x += r * Mi * pow(Mi, -1, m)
    return x % M


def sparse_table_supports(circuit, primes):
    """Build exact sparse support lists (period, support_set) without enumerating dense tables."""
    out = []
    # v binary validity tables: support {0, 1} mod p_i
    for p in primes:
        out.append((p, {0, 1}))
    # g gate tables: at most 4 accepting binary tuples on scope
    for i, gate in enumerate(circuit.gates, circuit.free + circuit.witness):
        op, *args = gate
        # Preserve distinct input wires (handles repeated inputs like xor(0,0))
        in_wires = sorted(set(args))
        scope_wires = sorted(set([i, *args]))
        period = prod(primes[h] for h in scope_wires)
        supp = set()
        for vals in product((0, 1), repeat=len(in_wires)):
            env = dict(zip(in_wires, vals))
            out_bit = OPS[op][1](*(env[a] for a in args))
            env[i] = out_bit
            j = crt_value([(env[h], primes[h]) for h in scope_wires])
            supp.add(j)
        assert len(supp) == 2 ** len(in_wires) <= 4
        out.append((period, supp))
    # designated output wire test: support {1} mod p_out
    out.append((primes[circuit.output], {1}))
    return out


def sparse_compile(circuit, primes):
    """Sparse compiler using U = 4*N_0 without dense table enumeration."""
    n0 = prod(primes)
    E = 4 * n0 + 1
    N = E * n0
    U = 4 * n0
    P_max = max(primes)
    supports = sparse_table_supports(circuit, primes)
    H = sum(len(s) for _, s in supports)
    v = circuit.size
    g = len(circuit.gates)
    assert H <= 2 * v + 4 * g + 1

    total = len(supports)
    mean_scaled = 0
    coeff = {}
    unmerged_count = 0
    unmerged_abs_sum = 0
    for period, supp in supports:
        assert n0 % period == 0
        mean_scaled += len(supp) * (U // period)
        # Only positions j in (S - 1) ∪ S ∪ (S + 1) mod period can have Δ²f(j) ≠ 0
        active = set()
        for a in supp:
            active.add((a - 1) % period)
            active.add(a)
            active.add((a + 1) % period)
        assert len(active) <= 3 * len(supp)
        for j in sorted(active):
            f_prev = 1 if (j - 1) % period in supp else 0
            f_cur = 1 if j in supp else 0
            f_next = 1 if (j + 1) % period in supp else 0
            diff = f_prev - 2 * f_cur + f_next
            if diff == 0:
                continue
            assert abs(diff) <= 2
            e = (E * j + period - 1) // period
            h = e * period - E * j
            assert 0 <= h < period
            weights = ((h + period) * (h + 2 * period), -2 * h * (h + 2 * period), h * (h + period))
            for l, w in enumerate(weights):
                contrib = diff * (n0 // period) * w
                assert abs(contrib) <= 12 * n0 * period
                unmerged_count += 1
                unmerged_abs_sum += abs(contrib)
                r = (N // period + (e + l) * n0) % N
                coeff[r] = coeff.get(r, 0) + contrib

    assert unmerged_count <= 9 * H
    assert unmerged_abs_sum <= 108 * H * n0 * (P_max ** 3)

    J = 1 + total + (sum(map(abs, coeff.values())) + U - 1) // U
    assert J <= 2 + (v + g + 1) + 27 * H * (P_max ** 3)
    offset = U * J * (E - 1) - mean_scaled
    coeff[n0] = coeff.get(n0, 0) + U * J * (E ** 2)
    terms = [(r, 2 * N * N * w) for r, w in sorted(coeff.items()) if w]

    shift = 0
    for i, p in enumerate(primes[: circuit.free]):
        weight = 1 << (circuit.free - i - 1)
        terms.append((N // p, -weight * p * p))
        shift += weight * ((p - 1) // 2)

    assert len(terms) <= 9 * H + 1 + circuit.free <= 54 * v + 10
    slack = 1 + N * N * U * ((abs(offset) + U - 1) // U + total + 1) + shift + (1 << circuit.free)
    a, b, L, V, ell = three["continuants"](N, terms, slack)
    c = 2 * b - N * a
    T = c * (L - 1) - N + 1
    H0, rem = divmod(c * L * (L - 1) + b * L - b - 1 + L, 2 * N * b)
    assert rem == 0 and H0 > V
    kappa = H0 - N * N * (offset + U * total) - shift
    assert N < b < c < 2 * b and gcd(N, b) == gcd(b, c) == gcd(N, c) == 1
    assert ell <= 3 * len(terms) + 4
    # Verify our Lean Theorem `sparse_theorem11_with_factors` explicit bit-length bound:
    u = v + 1
    BV = 14 * u * bit_len(P_max) + 2 * bit_len(u) + 55
    lean_out_bound = (330 * v + 232) * BV + 3
    lean_N_bound = 2 * v * bit_len(P_max) + 5
    assert bit_len(N) <= lean_N_bound
    for val in (b, c, T, kappa, L, H0):
        assert bit_len(abs(val)) <= lean_out_bound
    return {
        "N": N, "b": b, "c": c, "T": T, "kappa": kappa,
        "a": a, "L": L, "H0": H0, "V": V, "ell": ell,
        "H": H, "s": len(terms), "J": J, "lean_out_bound": lean_out_bound,
    }


def check_liftTest_density_contrast():
    """Confirm Verifier/Tests.lean's liftTest has Θ(P^3) nonzero entries vs ≤ 4 for sparseGateTest."""
    p_a, p_b, p_o = 11, 13, 17
    period = p_a * p_b * p_o
    # Gate: w_o = AND(w_a, w_b)
    dense_support = 0
    sparse_support = 0
    for j in range(period):
        ua, ub, uo = j % p_a, j % p_b, j % p_o
        # Verifier/Tests.lean readBits: u == 1 -> True, else False (maps 2..p-1 to False!)
        if (uo == 1) == ((ua == 1) and (ub == 1)):
            dense_support += 1
        # three.py / Followup.sparseGateTest: requires all residues in {0, 1}
        if ua in (0, 1) and ub in (0, 1) and uo == (ua & ub):
            sparse_support += 1
    assert sparse_support == 4
    # (p_a-1)*(p_b-1) + (p_a-1) + (p_b-1) non-AND pairs with uo != 1, plus (1,1,1)
    expected_dense = (p_a * p_b - 1) * (p_o - 1) + 1
    assert dense_support == expected_dense
    print(f"Density contrast for AND mod {p_a}*{p_b}*{p_o}={period}: "
          f"Verifier.liftTest={dense_support} nonzero entries vs sparseGateTest={sparse_support}")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled (no -O).")
    check_liftTest_density_contrast()

    # 1. Exact byte-for-byte comparison with three.py on 25+ diverse circuits
    rng = Random(20261215)
    circuits = [
        Circuit(0, 0, (("zero",),), 0),
        Circuit(0, 0, (("one",),), 0),
        Circuit(1, 0, (("not", 0),), 1),
        Circuit(0, 2, (), 0),
        Circuit(1, 1, (), 1),
        Circuit(2, 0, (), 0),
        Circuit(1, 1, (("or", 0, 1),), 2),
        Circuit(2, 0, (("nand", 0, 1),), 2),
        Circuit(1, 0, (("xor", 0, 0),), 1),
        Circuit(1, 2, (("and", 0, 1), ("xor", 3, 2)), 4),
        three["read"](RESEARCH / "encode/example.json"),
    ]
    # Add 20 random fan-in <= 2 circuits up to 6 wires
    bin_ops = ("and", "or", "xor", "nand")
    for _ in range(20):
        m = rng.randint(0, 3)
        n = rng.randint(0, 2)
        g = rng.randint(1, 3)
        if m + n == 0:
            gates = [("one",)]
            for k in range(1, g):
                gates.append(("not", k - 1))
        else:
            gates = []
            for k in range(g):
                cur = m + n + k
                kind = rng.choice(("bin", "bin", "un", "const"))
                if kind == "const":
                    gates.append((rng.choice(("zero", "one")),))
                elif kind == "un":
                    gates.append(("not", rng.randrange(cur)))
                else:
                    gates.append((rng.choice(bin_ops), rng.randrange(cur), rng.randrange(cur)))
        out = rng.randrange(m + n + g)
        circuits.append(Circuit(m, n, tuple(gates), out))

    for idx, c in enumerate(circuits):
        primes = three["prime_list"](c.size)
        enc_dense = three["compile_verifier"](c)
        res_sparse = sparse_compile(c, primes)
        for field in ("N", "b", "c", "T", "kappa", "a", "L", "H0", "V"):
            assert getattr(enc_dense, field) == res_sparse[field], (
                f"Mismatch on circuit {idx} field {field}"
            )
        assert enc_dense.quotients == res_sparse["ell"]
    print(f"Exact agreement with three.py on all {len(circuits)} circuits: PASS")

    # 2. Large-prime sparse stress test (5 wires, primes > 1000: >2.1e9 dense entries, 19 nonzero!)
    ex = three["read"](RESEARCH / "encode/example.json")
    big_primes = (1009, 1013, 1019, 1021, 1031)
    dense_size = sum(big_primes) + big_primes[ex.output] + sum(
        prod(big_primes[h] for h in set([i, *gate[1:]]))
        for i, gate in enumerate(ex.gates, ex.free + ex.witness)
    )
    res_big = sparse_compile(ex, big_primes)
    # Check accepting samples and block walls via independent floor-sum coin_count
    n0 = prod(big_primes)
    E = 4 * n0 + 1
    N, b, c_val, T, kappa = res_big["N"], res_big["b"], res_big["c"], res_big["T"], res_big["kappa"]
    accepted_count = 0
    for y in product((0, 1), repeat=ex.free):
        for z in product((0, 1), repeat=ex.witness):
            bits = ex.evaluate(y, z)
            if bits[ex.output]:
                j = crt_value(list(zip(bits, big_primes)))
                t = T + E * (j + 1) - 1
                expected_k = kappa + sum(bit << (ex.free - 1 - k) for k, bit in enumerate(y))
                assert coin_count((N, b, c_val), t) == expected_k
                assert coin_count((N, b, c_val), t - N) < kappa
                assert coin_count((N, b, c_val), t + N) >= kappa + (1 << ex.free)
                accepted_count += 1
    # Also check block boundaries T-1, T, T+N-1, T+N
    assert coin_count((N, b, c_val), T - 1) < kappa
    assert coin_count((N, b, c_val), T + N) >= kappa + (1 << ex.free)
    print(
        f"Large-prime sparse test (example.json, primes={big_primes}): "
        f"dense_entries={dense_size:,}, H={res_big['H']}, s={res_big['s']}, "
        f"ell={res_big['ell']}, max_coin_bits={c_val.bit_length():,}, "
        f"lean_bound={res_big['lean_out_bound']:,}, accepted_checked={accepted_count}: PASS"
    )


if __name__ == "__main__":
    main()
