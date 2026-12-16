"""Independent exact verification of the divisor bound tau(n) <= 2^1024 * n^(1/8)
used in inputs/reconstruction.md (line 37).

Verifies:
  1. pi(255) = 54 < 256 by direct primality enumeration.
  2. Exact proof steps:
       - p >= 256: a + 1 <= 2^a <= p^(a/8)  (exact integer power comparison (a+1)^8 <= p^a)
       - p < 256:  a + 1 <= 8*(q+1) <= 8*2^q <= 8*2^(a/8) <= 16*2^(a/8) for a = 8q + r
  3. Exact global supremum sup_{n >= 1} tau(n) / n^(1/8) across ALL positive integers n
     (using multiplicative decoupling over primes p < 256 and exact integer comparisons).
  4. Direct numerical check over:
       - all integers 1 <= n <= 100,000
       - smooth / primorial-power / superior highly composite candidates up to n > 10^200.
"""

from __future__ import annotations

import math
import time
from typing import List, Tuple

from test_common import is_prime


def verify_proof_steps() -> None:
    print("=" * 78)
    print("DIVISOR BOUND VERIFICATION: tau(n) <= 2^1024 * n^(1/8)")
    print("=" * 78)

    # 1. Exact count pi(255)
    primes_lt_256 = [p for p in range(2, 256) if is_prime(p)]
    pi_255 = len(primes_lt_256)
    assert pi_255 == 54, f"Expected pi(255) = 54, got {pi_255}"
    assert primes_lt_256[0] == 2 and primes_lt_256[-1] == 251
    print(f"  [1] Exact pi(255) = {pi_255} (< 256). Smallest={primes_lt_256[0]}, largest={primes_lt_256[-1]}.")

    # 2. Verify p >= 256 step: (a + 1) <= 2^a <= p^(a/8) <=> (a+1)^8 <= 2^(8a) <= p^a
    for a in range(0, 2000):
        assert a + 1 <= (1 << a), f"Failed a+1 <= 2^a at a={a}"
        assert (a + 1) ** 8 <= (1 << (8 * a)) <= (256 ** a)
        # First prime >= 256 is 257
        assert (a + 1) ** 8 <= (257 ** a)
    print("  [2] For all p >= 256 (first prime 257): verified (a+1)^8 <= 2^(8a) <= p^a for 0 <= a < 2000 (and inductively for all a >= 0).")

    # 3. Verify p < 256 step: a = 8q + r (0 <= r <= 7):
    #    a + 1 <= 8(q+1) <= 8 * 2^q <= 8 * 2^(a/8) <= 16 * 2^(a/8)
    #    Check exact integer version: (a + 1)^8 <= (16^8) * 2^a and even (a + 1)^8 <= (8^8) * 2^a!
    max_ratio_a = 0
    max_ratio_val = 0.0
    for a in range(0, 10_000):
        q, r = divmod(a, 8)
        assert 0 <= r <= 7
        assert q + 1 <= (1 << q)
        assert a + 1 <= 8 * (q + 1) <= 8 * (1 << q)
        assert (a + 1) ** 8 <= (8 ** 8) * (1 << a) < (16 ** 8) * (1 << a)
        # For any prime p >= 2, p^a >= 2^a, so (a+1)^8 <= 16^8 * p^a
        if a <= 200:
            ratio = (a + 1) / (2.0 ** (a / 8.0))
            if ratio > max_ratio_val:
                max_ratio_val = ratio
                max_ratio_a = a
    print(
        f"  [3] For all p < 256: verified a+1 <= 8(q+1) <= 8*2^q <= 8*2^(a/8) < 16*2^(a/8) for 0 <= a < 10000.\n"
        f"      True max of (a+1)/2^(a/8) is {max_ratio_val:.6f} at a={max_ratio_a} (< 8 < 16).\n"
        f"      Tighter constant from pi(255)=54: 16^54 = 2^{4*pi_255} (even 8^54 = 2^{3*pi_255}) << 2^1024."
    )

    # 4. Compute EXACT global maximizer n* of tau(n) / n^(1/8) over ALL positive integers n!
    #    Since tau(n)/n^(1/8) = prod_p ((a_p + 1) / p^(a_p / 8)), and for every p >= 256 the factor <= 1
    #    with equality at a_p = 0, the global maximum is attained by choosing for each p < 256 the integer
    #    a_p >= 0 maximizing (a + 1)^8 / p^a!
    #    Compare a -> a+1: ((a+2)/(a+1))^8 > p <=> (a+2)^8 > p * (a+1)^8.
    #    Since (a+2)/(a+1) is strictly decreasing in a, the factor is unimodal in a and peaks at the
    #    unique a_p where (a_p + 1)^8 > p * a_p^8 (for a_p >= 1) and (a_p + 2)^8 <= p * (a_p + 1)^8!
    opt_factors: List[Tuple[int, int]] = []
    n_star = 1
    tau_star = 1
    log2_sup = 0.0
    for p in primes_lt_256:
        a_opt = 0
        while (a_opt + 2) ** 8 > p * ((a_opt + 1) ** 8):
            a_opt += 1
        # Verify strict/weak optimality over a in [0, a_opt + 100]
        # Exact cross-multiplication: (a_opt+1)^8 / p^a_opt >= (a+1)^8 / p^a
        for a_chk in range(0, a_opt + 100):
            if a_chk >= a_opt:
                assert ((a_opt + 1) ** 8) * (p ** (a_chk - a_opt)) >= (a_chk + 1) ** 8
            else:
                assert (a_opt + 1) ** 8 >= ((a_chk + 1) ** 8) * (p ** (a_opt - a_chk))
        if a_opt > 0:
            opt_factors.append((p, a_opt))
            n_star *= p ** a_opt
            tau_star *= a_opt + 1
            log2_sup += math.log2(a_opt + 1) - (a_opt / 8.0) * math.log2(p)

    # Exact integer proof that tau(n*)^8 <= (2^1024)^8 * n* AND check tight integer power of 2!
    ceil_log2_sup = math.ceil(log2_sup)
    assert (tau_star ** 8) <= (1 << (8 * ceil_log2_sup)) * n_star
    assert (tau_star ** 8) > (1 << (8 * (ceil_log2_sup - 1))) * n_star
    assert (tau_star ** 8) < (1 << (8 * 1024)) * n_star

    print(f"\n  [4] EXACT GLOBAL SUPREMUM over ALL n in Z_>0:")
    print(f"      Maximizer n* uses all {len(opt_factors)} primes p <= {opt_factors[-1][0]} (with exponents {opt_factors[:8]} ... {opt_factors[-4:]})")
    print(f"      n* has {n_star.bit_length()} bits (~10^{math.log10(n_star):.2f}), tau(n*) = {tau_star:.4e}")
    print(f"      EXACT global max tau(n*)/(n*)^(1/8) = 2^{log2_sup:.6f} (~{2**log2_sup:.4e})")
    print(f"      Exact integer check: 2^{ceil_log2_sup - 1} < sup < 2^{ceil_log2_sup} << 2^216 << 2^1024!")

    # 5. Exhaustive check over 1 <= n <= 100,000 via divisor sieve
    LIMIT = 100_000
    tau_arr = [0] * (LIMIT + 1)
    for d in range(1, LIMIT + 1):
        for m in range(d, LIMIT + 1, d):
            tau_arr[m] += 1

    best_n_small = 1
    best_r_small = 1.0
    for n in range(1, LIMIT + 1):
        t = tau_arr[n]
        # Exact check against global supremum bound 2^ceil_log2_sup and formal bound 2^1024
        assert (t ** 8) <= (1 << (8 * ceil_log2_sup)) * n
        r = t / (n ** 0.125)
        if r > best_r_small:
            best_r_small = r
            best_n_small = n
    print(
        f"\n  [5] Exhaustive check over 1 <= n <= {LIMIT:,}: ALL satisfy tau(n) <= 2^{ceil_log2_sup} * n^(1/8) << 2^1024 * n^(1/8).\n"
        f"      Max on [1, {LIMIT:,}]: n={best_n_small} (tau={tau_arr[best_n_small]}), "
        f"tau(n)/n^(1/8) = {best_r_small:.4f} (2^{math.log2(best_r_small):.4f})."
    )

    # 6. Check smooth / highly composite / huge primorial-power numbers up to n > 10^200
    primes_100 = [p for p in range(2, 600) if is_prime(p)][:100]
    huge_tests = []
    # Primorials p_k#^e for various k and e
    for k in [5, 10, 20, 35, 54, 75, 100]:
        for e in [1, 2, 4, 8, 12]:
            n_val = 1
            t_val = 1
            for p in primes_100[:k]:
                n_val *= p ** e
                t_val *= e + 1
            assert (t_val ** 8) <= (1 << (8 * ceil_log2_sup)) * n_val
            assert (t_val ** 8) <= (1 << (8 * 1024)) * n_val
            huge_tests.append((k, e, n_val.bit_length(), math.log2(t_val) - (math.log2(n_val) / 8.0)))

    # Also test Ramanujan-style superior highly composite numbers for eps = 1/k
    shc_checked = 0
    for denom in range(3, 40):
        n_val = 1
        t_val = 1
        for p in primes_100:
            # a_p = floor(1 / (p^(1/denom) - 1))
            a_p = int(math.floor(1.0 / (p ** (1.0 / denom) - 1.0)))
            if a_p == 0:
                break
            n_val *= p ** a_p
            t_val *= a_p + 1
        assert (t_val ** 8) <= (1 << (8 * ceil_log2_sup)) * n_val
        assert (t_val ** 8) <= (1 << (8 * 1024)) * n_val
        shc_checked += 1

    max_bits_tested = max(x[2] for x in huge_tests)
    max_log2_tested = max(x[3] for x in huge_tests)
    print(
        f"  [6] Smooth/primorial-power ({len(huge_tests)} cases, up to {max_bits_tested} bits ~10^{max_bits_tested*0.30103:.0f}) "
        f"and {shc_checked} superior highly composite numbers:\n"
        f"      Max observed log2(tau(n)/n^(1/8)) = {max_log2_tested:.4f} <= global sup {log2_sup:.4f} << 1024."
    )
    print("=" * 78)
    print("DIVISOR BOUND VERIFICATION: ALL CHECKS PASSED")
    print("=" * 78)


if __name__ == "__main__":
    t0 = time.perf_counter()
    verify_proof_steps()
    print(f"Elapsed: {time.perf_counter() - t0:.2f}s")
