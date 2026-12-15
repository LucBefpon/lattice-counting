"""Construct the triangle and the three weights for a supplied list of integers."""
from pathlib import Path
from runpy import run_path
import argparse


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("values", type=int, nargs="+", help="entries of the list")
    values = parser.parse_args().values
    checks = Path(__file__).resolve().parent / "research" / "checks"
    coins = run_path(str(checks / "three_coins.py"))
    triangle = coins["triangle"]
    data, offset = triangle["direct"](values)
    _, _, _, b, c, R, _, L, M = data
    Q, A, B, N, K, _ = coins["lift"](values)
    if K != offset:
        raise ArithmeticError("offset mismatch")

    print("Triangle T0 from Proposition 3.1")
    print(f"  {2*M} i <= {2*R-1}")
    print(f"  {R} y >= {L} - i")
    print(f"  {b} y <= {c} (i + {R})")
    print(f"M = {M}, K = {K}")
    print(f"Coin weights (Q, A, B) = ({Q}, {A}, {B})")
    print(f"N = {N}")
    print("z | points in (M+z) T0 | representations of N+z | count minus K")
    for z, value in enumerate(values):
        points = triangle["count_triangle"](data, M+z)
        reps = coins["three"](Q, A, B, N+z)
        if reps != points or points - K != value:
            raise ArithmeticError(f"check failed at index {z}")
        print(f"{z} | {points} | {reps} | {points-K}")


if __name__ == "__main__":
    main()
