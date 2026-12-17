"""Enclose the gap-eleven Euler product and check the exact finite symmetries."""

from decimal import Decimal
from fractions import Fraction
from math import isqrt
from pathlib import Path
from runpy import run_path


def product_density_bounds(cutoff, scale):
    prime = bytearray(b"\x01") * (cutoff + 1)
    prime[:2] = b"\x00\x00"
    for q in range(2, isqrt(cutoff) + 1):
        if prime[q]:
            prime[q*q::q] = bytes((cutoff-q*q)//q+1)
    lo = hi = scale
    for q in range(3, cutoff + 1):
        if not prime[q] or q % 11 not in (3, 4, 5, 9):
            continue
        denominator = q**5 - 1
        numerator = denominator - q**3
        lo = lo * numerator // denominator
        hi = (hi * numerator + denominator - 1) // denominator
    # The probability of the union of all remaining marked prime factors is
    # at most (1-(cutoff+1)^-5)^-1 times sum_{n>cutoff} n^-2.
    tail = Fraction((cutoff+1)**5, cutoff * ((cutoff+1)**5 - 1))
    density_lo = Fraction(1, 10) + Fraction(2, 5)*(1 - Fraction(hi, scale))
    density_hi = Fraction(1, 10) + Fraction(2, 5)*(1 - Fraction(lo, scale) + tail)
    return density_lo, density_hi


def finite_comparison(limit):
    helpers = run_path(str(Path(__file__).with_name("check-four-prime-shifts.py")))
    table = helpers["prime_table"](limit)
    total = doubled = structurally_doubled = 0
    for p in range(13, limit+1, 4):
        if table[p] != p:
            continue
        x = (p+11)//4
        factors = helpers["factor"](x, table)
        bins = [0]*11
        for divisor in helpers["divisors"]({q: 2*v for q, v in factors.items()}):
            bins[divisor % 11] += 1
        marked = any(q % 11 in (3, 4, 5, 9) and v % 5 == 2 for q, v in factors.items())
        full_rotation = all(bins[a] == bins[3*a % 11] for a in range(1, 11))
        assert marked == full_rotation
        equality = bins[(-p*x) % 11] == bins[(-x) % 11]
        predicted = p % 11 == 1 or (marked and p % 11 in (3, 4, 5, 9))
        assert not predicted or equality
        if marked and p % 11 not in (1, 3, 4, 5, 9):
            assert bins[(-p*x) % 11] < bins[(-x) % 11]
        total += 1
        doubled += equality
        structurally_doubled += predicted
    return total, doubled, structurally_doubled


if __name__ == "__main__":
    lower, upper = product_density_bounds(10_000_000, 10**22)
    decimal_lower = Decimal(lower.numerator)/Decimal(lower.denominator)
    decimal_upper = Decimal(upper.numerator)/Decimal(upper.denominator)
    # Round outwards to twelve decimal places using exact integer arithmetic.
    print("Certified density interval:")
    scale = 10**12
    print(Decimal(lower.numerator*scale//lower.denominator)/scale,
          Decimal(-(-upper.numerator*scale//upper.denominator))/scale)
    assert decimal_lower < decimal_upper
    checked, equal, forced = finite_comparison(250_000)
    print(f"{checked} prime inputs checked; {equal} exact equalities,"
          f" including {forced} explained by the stabilizer.")
