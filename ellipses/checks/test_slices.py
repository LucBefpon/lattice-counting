"""Finite checks of the horizontal slice error bound with rational bounds for pi."""
from math import isqrt

def check(a, b, c):
    x, y = isqrt(c // a), isqrt(c // b)
    rows = sum(2 * isqrt((c - b*j*j) // a) + 1 for j in range(-y, y+1))
    cols = sum(2 * isqrt((c - a*i*i) // b) + 1 for i in range(-x, x+1))
    assert rows == cols
    delta = 2*y + 1 + 2*(x+1)
    # 333/106 < pi < 355/113. Clear denominators before squaring.
    assert (max(0, rows-delta)*106)**2 * a*b <= (333*c)**2
    assert (rows+delta)**2 * 113**2 * a*b >= (355*c)**2
    if y >= 17:
        assert delta <= 12*x

if __name__ == '__main__':
    count = 0
    for a in range(1, 9):
        for b in range(a, 9):
            for c in [*range(1, 121), 289, 512, 4096, 16384, 65536]:
                check(a, b, c)
                count += 1
    print(f'PASS horizontal slice bound on {count} ellipses')
