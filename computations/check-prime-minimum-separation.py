"""Verify the 857-digit prime separating the two shift tests from a quartet.

Uses Pocklington's theorem with known factored part B5^2 of p-1, and
checks the ordered quartet by exact rational arithmetic. Python 3.8+.
"""

from fractions import Fraction
from math import gcd, isqrt, prod


def require(claim, description):
    if not claim:
        raise ValueError(description)


def main():
    primes = [n for n in range(2, 998)
              if all(n % d for d in range(2, isqrt(n) + 1))]
    modulus = 18_918_900 * prod(primes)
    x = 222_671 * modulus
    p = 1 + 5 * x**2
    known = modulus**2
    require((p - 1) % known == 0 and known**2 > p, 'Pocklington size bound')
    remaining = known
    for q in primes:
        while remaining % q == 0:
            remaining //= q
    require(remaining == 1, 'complete factorization of known part')
    for base in (1039, 2, 5):
        require(pow(base, p - 1, p) == 1, 'Fermat congruence')
    for q in primes:
        base = 5 if q == 3 else (2 if q in (5, 61, 149) else 1039)
        require(gcd(pow(base, (p - 1) // q, p) - 1, p) == 1,
                f'Pocklington gcd at {q}')
    print(f'Pocklington certified p = 1 + 5*(222671*B5)^2 ({len(str(p))} digits).')

    T = x**2 + 1
    require((p - 1) % modulus == 0 and p % 20 == 1, 'residual progression')
    require((p + 4) // 5 == T and (4 * p + 1) // 5 == (2 * x)**2 + 1,
            'both shifted cofactors have the form square plus one')
    require(T % 1009 == 0, '1009 divides the minimum denominator')
    ds = [T, p * (T // 1009) * 253, p * T * 23 * 4, p * T * 253 * 4]
    require(ds[0] == p // 5 + 1 and all(a < b for a, b in zip(ds, ds[1:])),
            'minimum first denominator and strict ordering')
    require(ds[0] % p != 0 and all(d % p == 0 for d in ds[1:]),
            'divisibility pattern')
    require(sum(Fraction(1, d) for d in ds) == Fraction(5, p), 'quartet equality')
    print('Verified strict quartet at floor(p/5)+1, with last three denominators divisible by p.')
    print('Both shifted cofactors are squares plus one. The Lean separation theorem excludes a triple at this first denominator.')


if __name__ == '__main__':
    main()
