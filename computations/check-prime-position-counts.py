"""Compare exact residue counts with direct enumeration of the middle denominator."""

from collections import Counter
from pathlib import Path
from runpy import run_path
from math import prod

previous = run_path(str(Path(__file__).with_name("check-four-prime-shifts.py")))
prime_table = previous["prime_table"]
divisors = previous["divisors"]
factor = previous["factor"]


def residue_counts(k, p, x, smallest):
    h = k*x-p
    ds = divisors({q: 2*v for q, v in factor(x, smallest).items()})
    first = sum((d+p*x) % h == 0 for d in ds)
    second = sum((d+x) % h == 0 for d in ds) - (2 % h == 0)
    assert second % 2 == 0
    return first, second // 2


def scan_middle(k, p, x):
    h = k*x-p
    n = p*x
    first = second = 0
    # 1/y < h/n < 2/y for strict y<z.
    for y in range(n//h + 1, (2*n-1)//h + 1):
        z, remainder = divmod(n*y, h*y-n)
        if remainder == 0:
            assert x < y < z and k*x*y*z == p*(x*y+x*z+y*z)
            assert z % p == 0
            if y % p == 0:
                second += 1
            else:
                first += 1
    return first, second


def main():
    limit = 250_000
    smallest = prime_table(limit)
    checked = 0
    rotations = 0
    outcomes = Counter()
    for p in range(3, limit+1, 2):
        if smallest[p] != p:
            continue
        if p <= 200:
            for k in range(2, min(p, 10)):
                for j in range(1, 7):
                    x = p//k+j
                    if k*x-p >= p:
                        continue
                    expected = residue_counts(k, p, x, smallest)
                    assert expected == scan_middle(k, p, x), (k, p, x)
                    checked += 1
        if p > 7:
            first = sum(residue_counts(4, p, p//4+1, smallest))
            x = p//4+2
            count_i, count_ii = residue_counts(4, p, x, smallest)
            second = count_i+count_ii
            outcomes["first wins" if first > second else
                     "second wins" if second > first else "tie"] += 1
            if p % 4 == 1:
                factors = factor(x, smallest)
                if any(q % 7 in (2, 4) and v == 1 for q, v in factors.items()):
                    total = prod(2*v+1 for v in factors.values())
                    bias = prod(2*v+1 for q, v in factors.items() if q % 7 in (1, 2, 4))
                    sign = 1 if p % 7 in (1, 2, 4) else -1
                    assert 6*count_i == total-bias
                    assert 12*count_ii == total-sign*bias
                    rotations += 1
    print(f"{checked} numerator/prime/position comparisons passed.")
    print(f"Finite total-count comparison for 7 < p <= {limit}: {dict(outcomes)}")
    print(f"Both exact quadratic-coset formulas agreed at {rotations} eligible primes.")


if __name__ == "__main__":
    main()
