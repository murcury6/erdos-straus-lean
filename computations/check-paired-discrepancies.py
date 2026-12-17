"""Check actual ordered unit-fraction solutions and the seven-power residue orbit."""

from fractions import Fraction
from math import isqrt


def primes(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for n in range(2, isqrt(limit) + 1):
        if sieve[n]:
            sieve[n*n::n] = bytes((limit-n*n)//n + 1)
    return (n for n in range(2, limit + 1) if sieve[n])


def square_divisors(x, p):
    """Return divisors of (px)^2 from trial division of x, with 0<x<p."""
    assert 0 < x < p
    divisors = [1]
    factor = 2
    while factor * factor <= x:
        exponent = 0
        while x % factor == 0:
            x //= factor
            exponent += 1
        if exponent:
            divisors = [d * factor**j for d in divisors for j in range(2*exponent + 1)]
        factor += 1
    if x > 1:
        divisors = [d * x**j for d in divisors for j in range(3)]
    return (d * p**j for d in divisors for j in range(3))


def counts(k, p, h):
    x, rem = divmod(p+h, k)
    assert rem == 0
    n = p*x
    totals = [0, 0, 0]
    for d in square_divisors(x, p):
        y, ry = divmod(n+d, h)
        z, rz = divmod(n+n*n//d, h)
        if ry == rz == 0 and x < y < z:
            assert Fraction(k, p) == Fraction(1, x) + Fraction(1, y) + Fraction(1, z)
            totals[(y % p == 0) + (z % p == 0)] += 1
    assert totals[0] == 0
    return totals[1], totals[2]


def exponent(n, q):
    assert n > 0
    e = 0
    while n % q == 0:
        n //= q
        e += 1
    return e


def main():
    h, q = 3, 7
    seen = set()
    checked = 0
    for p in primes(200_000):
        if p % 84 != 53:
            continue
        e = exponent((p+h)//28, q)
        i4, ii4 = counts(4, p, h)
        i28, ii28 = counts(28, p, h)
        a, b = 2*ii4-i4, 2*ii28-i28
        assert b > 0 and (2*e+1)*a == (2*e+3)*b, (p, e, a, b)
        checked += 1
        if e not in seen and min(i4, ii4, i28, ii28) > 0:
            print(f"p={p}, e={e}, counts at 4 and 28: {(i4,ii4)}, {(i28,ii28)}, ratio={Fraction(a,b)}")
            seen.add(e)
    print(f"Verified actual counts at gap 3 for all {checked} eligible primes through 200000.")

    tower_prime = 60_285_677
    assert all(tower_prime % n for n in range(2, isqrt(tower_prime) + 1))
    rows = [counts(4*91**j, tower_prime, 3) for j in (3, 2, 1, 0)]
    discrepancies = [2*ii - i for i, ii in rows]
    assert discrepancies == [1, 9, 25, 49]
    assert rows == [(7*v, 4*v) for v in discrepancies]
    print(f"p={tower_prime}, numerator multiplier 91: {rows}, discrepancies {discrepancies}.")

    cube_prime = 351_474_557_249
    assert all(cube_prime % n for n in range(2, isqrt(cube_prime) + 1))
    cube_rows = [counts(4*1729**j, cube_prime, 3) for j in (3, 2, 1, 0)]
    assert cube_rows == [(v**3, v**3) for v in (1, 3, 5, 7)]
    print(f"p={cube_prime}, numerator multiplier 1729: {cube_rows}.")

    for m in range(1, 5):
        modulus = 7**m
        for start in (0, 11):
            residues = [((53 + pow(3, 1+6*i, 28*modulus)) // 28) % modulus
                        for i in range(start, start + modulus)]
            assert sorted(residues) == list(range(modulus))
            for e in range(m):
                assert sum(exponent(v, 7) == e for v in residues if v) == 6*7**(m-e-1)
    print("Verified the arithmetic residue permutations in blocks of lengths 7, 49, 343 and 2401.")


if __name__ == "__main__":
    main()
