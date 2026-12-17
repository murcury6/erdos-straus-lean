"""Reproduce the prime examples by enumerating strictly ordered rational expansions."""

from fractions import Fraction
from math import isqrt
from pathlib import Path
from runpy import run_path

counts = run_path(str(Path(__file__).with_name("check-paired-discrepancies.py")))["counts"]


def actual_row(r, p, x):
    assert p > 3 and p % 3 == 2 and p == 4*r*r*x - 3
    assert all(p % d for d in range(2, isqrt(p) + 1))
    return [counts(4*r**j, p, 3) for j in (2, 1, 0)]


def main():
    rows = [
        (4459, 16_144_736_969, 203, [3, 27, 75]),
        (4459, 8_212_263_029_513, 103_259, [7, 63, 143]),
        (91, 1_159_337, 35, [3, 15, 35]),
        (91, 2_153_057, 65, [3, 15, 35]),
        (343, 6_588_341, 14, [3, 9, 15]),
    ]
    for r, p, x, expected in rows:
        pairs = actual_row(r, p, x)
        assert pairs == [(n, n) for n in expected]
        ratios = [Fraction(n, expected[0]) for n in expected]
        print(f"p={p}, r={r}, x={x}: {pairs}; ratios {', '.join(map(str, ratios))}")

    assert counts(4, 29, 3) == (3, 2)
    assert counts(16, 29, 3) == (1, 1)
    for a in range(75):
        for b in range(75):
            f = lambda i: (1+Fraction(6*i, 2*a+1))*(1+Fraction(2*i, 2*b+1))
            assert (f(1) == 9) == ((a, b) in {(1, 0), (0, 3)})
            assert (f(1) == 9 and f(2) == 25) == ((a, b) == (1, 0))
    print("Verified all displayed prime examples and 5625 valuation profiles.")


if __name__ == "__main__":
    main()
