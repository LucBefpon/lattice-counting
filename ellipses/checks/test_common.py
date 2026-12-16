"""Independent exact arithmetic utilities and ellipse counting oracles.

Re-implemented strictly from the mathematical definitions in:
  - inputs/ellipses.tex
  - inputs/reconstruction.md
  - inputs/paths.tex (Lemma 2.2)

Uses only Python standard library with arbitrary-precision integers.
"""

from __future__ import annotations

import math
from typing import Iterable, List, Tuple


# ---------------------------------------------------------------------------
# Independent exact ellipse oracles E(a, b, c) = #{(x,y) in Z^2: ax^2+by^2<=c}
# ---------------------------------------------------------------------------

def ellipse_count_by_x(a: int, b: int, c: int) -> int:
    """Exact count of (x, y) in Z^2 with a*x^2 + b*y^2 <= c, summing over x."""
    if a <= 0 or b <= 0:
        raise ValueError(f"Coefficients must be positive: a={a}, b={b}")
    if c < 0:
        return 0
    isqrt = math.isqrt
    max_x = isqrt(c // a)
    # x = 0 contribution
    total = 1 + 2 * isqrt(c // b)
    # x > 0 contributions (doubled for +/- x)
    for x in range(1, max_x + 1):
        rem = c - a * x * x
        total += 2 * (1 + 2 * isqrt(rem // b))
    return total


def ellipse_count_by_y(a: int, b: int, c: int) -> int:
    """Exact count of (x, y) in Z^2 with a*x^2 + b*y^2 <= c, summing over y."""
    if a <= 0 or b <= 0:
        raise ValueError(f"Coefficients must be positive: a={a}, b={b}")
    if c < 0:
        return 0
    isqrt = math.isqrt
    max_y = isqrt(c // b)
    # y = 0 contribution
    total = 1 + 2 * isqrt(c // a)
    # y > 0 contributions (doubled for +/- y)
    for y in range(1, max_y + 1):
        rem = c - b * y * y
        total += 2 * (1 + 2 * isqrt(rem // a))
    return total


def ellipse_count_bruteforce(a: int, b: int, c: int) -> int:
    """Naive 2D grid scan for tiny ellipses (independent ground truth)."""
    if a <= 0 or b <= 0:
        raise ValueError(f"Coefficients must be positive: a={a}, b={b}")
    if c < 0:
        return 0
    max_x = math.isqrt(c // a)
    max_y = math.isqrt(c // b)
    total = 0
    for x in range(-max_x, max_x + 1):
        ax2 = a * x * x
        for y in range(-max_y, max_y + 1):
            if ax2 + b * y * y <= c:
                total += 1
    return total


def ellipse_count_fast(a: int, b: int, c: int) -> int:
    """Exact count choosing the shorter axis to iterate over."""
    if a <= 0 or b <= 0:
        raise ValueError(f"Coefficients must be positive: a={a}, b={b}")
    if c < 0:
        return 0
    if a >= b:
        return ellipse_count_by_x(a, b, c)
    return ellipse_count_by_y(a, b, c)


def ellipse_count_verified(a: int, b: int, c: int, brute_limit: int = 100_000) -> int:
    """Cross-check BOTH axis-sum oracles (and brute-force when small)."""
    if a <= 0 or b <= 0 or c <= 0:
        raise ValueError(f"Oracle requires positive (a,b,c), got ({a},{b},{c})")
    max_x = math.isqrt(c // a)
    max_y = math.isqrt(c // b)
    # Always run shorter axis; run both if both axes are manageable
    if max_x <= 250_000 and max_y <= 250_000:
        cx = ellipse_count_by_x(a, b, c)
        cy = ellipse_count_by_y(a, b, c)
        assert cx == cy, f"Oracle mismatch on ({a},{b},{c}): by_x={cx} vs by_y={cy}"
        if (2 * max_x + 1) * (2 * max_y + 1) <= brute_limit:
            cb = ellipse_count_bruteforce(a, b, c)
            assert cx == cb, f"Bruteforce mismatch on ({a},{b},{c}): {cx} vs {cb}"
        return cx
    return ellipse_count_fast(a, b, c)


def ellipse_shell_count(a: int, b: int, c_lo: int, c_hi: int, verify: bool = False) -> int:
    """Count (x, y) in Z^2 with c_lo <= a*x^2 + b*y^2 <= c_hi via two oracle calls.

    Asserts all oracle arguments are strictly positive integers, matching the
    strict oracle specification in ellipses.tex and reconstruction.md.
    """
    assert a > 0 and b > 0, f"Non-positive coefficients: a={a}, b={b}"
    assert c_hi > 0, f"Non-positive upper threshold: c_hi={c_hi}"
    assert c_lo - 1 > 0, f"Non-positive lower-1 threshold: c_lo - 1={c_lo - 1}"
    if verify:
        hi = ellipse_count_verified(a, b, c_hi)
        lo = ellipse_count_verified(a, b, c_lo - 1)
    else:
        hi = ellipse_count_fast(a, b, c_hi)
        lo = ellipse_count_fast(a, b, c_lo - 1)
    return hi - lo


def enumerate_ellipse_shell(a: int, b: int, c_lo: int, c_hi: int) -> List[Tuple[int, int]]:
    """Enumerate ALL (x, y) in Z^2 with c_lo <= a*x^2 + b*y^2 <= c_hi.

    Iterates along the shorter axis and enumerates only the thin annular band
    along the other axis.
    """
    assert a > 0 and b > 0
    if c_hi < 0 or c_hi < c_lo:
        return []
    isqrt = math.isqrt
    pts: List[Tuple[int, int]] = []
    if a >= b:
        max_x = isqrt(c_hi // a)
        for x in range(0, max_x + 1):
            ax2 = a * x * x
            rem_hi = c_hi - ax2
            if rem_hi < 0:
                continue
            y_hi = isqrt(rem_hi // b)
            rem_lo = c_lo - ax2
            if rem_lo <= 0:
                y_lo = 0
            else:
                # smallest y >= 0 with b*y^2 >= rem_lo
                q = (rem_lo + b - 1) // b
                y_lo = isqrt(q)
                if y_lo * y_lo < q:
                    y_lo += 1
            if y_lo > y_hi:
                continue
            xs = [0] if x == 0 else [-x, x]
            for y in range(y_lo, y_hi + 1):
                ys = [0] if y == 0 else [-y, y]
                for xv in xs:
                    for yv in ys:
                        pts.append((xv, yv))
    else:
        max_y = isqrt(c_hi // b)
        for y in range(0, max_y + 1):
            by2 = b * y * y
            rem_hi = c_hi - by2
            if rem_hi < 0:
                continue
            x_hi = isqrt(rem_hi // a)
            rem_lo = c_lo - by2
            if rem_lo <= 0:
                x_lo = 0
            else:
                q = (rem_lo + a - 1) // a
                x_lo = isqrt(q)
                if x_lo * x_lo < q:
                    x_lo += 1
            if x_lo > x_hi:
                continue
            ys = [0] if y == 0 else [-y, y]
            for x in range(x_lo, x_hi + 1):
                xs = [0] if x == 0 else [-x, x]
                for xv in xs:
                    for yv in ys:
                        pts.append((xv, yv))
    return pts


# ---------------------------------------------------------------------------
# Basic arithmetic helpers
# ---------------------------------------------------------------------------

def ceil_div(num: int, den: int) -> int:
    """Exact ceiling division ceil(num / den) for den > 0, any signed num."""
    assert den > 0
    return -(-num // den)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def first_primes_above(min_val: int, count: int) -> List[int]:
    """Return the first `count` primes strictly greater than `min_val`."""
    res: List[int] = []
    cand = max(2, min_val + 1)
    while len(res) < count:
        if is_prime(cand):
            res.append(cand)
        cand += 1
    return res


def least_prime_power_gt(p: int, bound: int) -> int:
    """Return the least power p^e (e >= 1) strictly greater than bound."""
    q = p
    while q <= bound:
        q *= p
    return q


def bruteforce_subset_sum(weights: List[int], target: int) -> int:
    """Exact subset sum count by exhaustive enumeration over 2^n subsets."""
    n = len(weights)
    count = 0
    for mask in range(1 << n):
        s = 0
        for i in range(n):
            if (mask >> i) & 1:
                s += weights[i]
        if s == target:
            count += 1
    return count


def factorize_trial(n: int) -> List[Tuple[int, int]]:
    """Exact prime factorization of small/medium positive integer n."""
    assert n >= 1
    factors: List[Tuple[int, int]] = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            factors.append((d, e))
        d = 3 if d == 2 else d + 2
    if n > 1:
        factors.append((n, 1))
    return factors


def tau_from_factors(factors: Iterable[Tuple[int, int]]) -> int:
    t = 1
    for _, e in factors:
        t *= e + 1
    return t


def bit_len(n: int) -> int:
    assert n >= 1
    return n.bit_length()
