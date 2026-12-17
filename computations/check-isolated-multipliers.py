"""Check the large-gap argument, its size hypothesis and an actual isolated minimum."""

from fractions import Fraction
from math import isqrt, lcm


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def square_divisors(j):
    """Factor j, then double each exponent to enumerate divisors of j²."""
    values, f = [1], 2
    while f * f <= j:
        e = 0
        while j % f == 0:
            e += 1
            j //= f
        if e:
            values = [v * f**i for v in values for i in range(2 * e + 1)]
        f += 1
    if j > 1:
        values = [v * t for v in values for t in (1, j, j*j)]
    return values


def stress_rigidity():
    # For k*j = s*q+1 and p = -c (mod q), q | p*j+d iff k*d = c (mod q).
    tests = hits = 0
    for j in range(1, 251):
        ds = square_divisors(j)
        for k in range(4, 12):
            for s in range(1, 13):
                q, rem = divmod(k*j - 1, s)
                if rem:
                    continue
                for c in range(1, isqrt((q - 1) // (4*s*s)) + 1):
                    if c % k == 0:
                        continue
                    allowed = [d for d in ds if (k*d - c) % q == 0]
                    assert allowed == ([c*j] if j % c == 0 else []), (k, j, s, q, c)
                    tests += 1
                    hits += bool(allowed)
    print(f"Local rigidity: {tests} tests including {hits} successful residues.")


def localized_collisions():
    # Check only gaps s*q through twice the target, without imposing the many
    # unrelated congruences needed to exclude every other gap in the proof.
    r, c, q, p = 9, 17, 375103, 1109646949321
    slopes = [s for s in range(1, 2*r + 1) if (s*q + 1) % 4 == 0]
    assert prime(q) and prime(p) and p > 2*r*q
    assert (r*q + 1) % (4*c) == 0 and q > 4*c*c*(2*r)**2
    assert p % lcm(840, *slopes) == 1 and (p + c) % q == 0
    for s in slopes:
        j = (s*q + 1) // 4
        allowed = [d for d in square_divisors(j) if (p*j + d) % (s*q) == 0]
        assert allowed == ([c*j] if s == r else []), (s, j, allowed)
    print(f"CRT check at q={q}, p={p}: among s={slopes} only s={r} works.")

    # With a smaller q the earlier gap 5*q succeeds despite c not dividing j.
    r, c, q, p, s = 29, 57, 283, 3069361, 5
    i, j = (s*q + 1) // 4, (r*q + 1) // 4
    assert prime(q) and prime(p) and p > r*q and (p + c) % q == 0
    assert p % lcm(840, s, r) == 1 and c % 4 and q <= 4*c*c*s*s
    assert 4*j == r*q + 1 and j % c == 0 and (p*j + c*j) % (r*q) == 0
    assert 4*i == s*q + 1 and i % c and i*i % 3481 == (p*i + 3481) % (s*q) == 0
    print(f"Without the size bound: c={c}, q={q}, p={p}, early i={i}, d=3481.")


def direct_pairs(p, j):
    # Write g/n = 1/y + 1/z with y <= z. Then n/g < y <= 2n/g.
    n, g = p*j, 4*j - 1
    for y in range(n // g + 1, 2*n // g + 1):
        z, remainder = divmod(n*y, g*y - n)
        if not remainder:
            assert Fraction(4, p) == Fraction(1, n) + Fraction(1, y) + Fraction(1, z)
            yield n, y, z


def isolated_minimum():
    primes = [p for p in range(841, 3362, 840) if prime(p)]
    assert primes == [2521, 3361]
    for p in primes:
        hits = {j: pairs for j in range(1, 171) if (pairs := list(direct_pairs(p, j)))}
        if p == 2521:
            assert min(hits) == 12 and prime(4*12 - 1)
            continue
        assert list(hits) == [25, 170] and 4*25 - 1 == 9*11
        assert hits[25] == [(84025, 850, 571370)]
        assert hits[170] == [(571370, 850, 84025)]
        print(f"p={p}: first j=25, denominators={hits[25][0]}, next j=170.")


if __name__ == "__main__":
    stress_rigidity()
    localized_collisions()
    isolated_minimum()
