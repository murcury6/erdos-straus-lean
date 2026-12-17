"""Finite consistency tests for the polynomial isolation argument.

This script is separate from the Lean audit. It checks the local sampling
law and factorization used to count possible competitors.
"""
from collections import Counter
from math import gcd, isqrt


def divisors(n):
    for i in range(1, isqrt(n)+1):
        if n % i == 0:
            yield i
            if i*i != n:
                yield n//i


def square_divisors(n):
    # Independent implementation using products of two divisors of n.
    ds = list(divisors(n))
    return {x*y for x in ds for y in ds}


def test(base, C, q, limit):
    assert all(q % a for a in range(2, isqrt(q)+1))
    assert (q+1) % (4*C) == 0 and q % 4 == 3 and gcd(base, q) == 1
    assert (-C) % base == 1
    cases = Counter()
    for s in range(1, limit+1, 4):
        i = (s*q+1)//4
        t = s
        while t % q == 0:
            t //= q
        power = s//t
        # A uniform square with a fixed root 1 at the base, restricted to t.
        common = gcd(base, t)
        roots = [v for v in range(1, t+1, common) if gcd(v, t) == 1]
        squares = Counter((v*v) % t for v in roots)
        assert len(set(squares.values())) == 1
        # Independently lift -C modulo q to the free q-adic digits.
        lifts = [(-C+b*q) % (q*power) for b in range(power)]
        assert len(set(lifts)) == power
        units = sum(gcd(v, t) == 1 for v in range(1, t+1))
        roots_one = sum(v*v % t == 1 % t for v in range(1, t+1))
        # The reciprocal size of the sample space bounds the probability
        # of any one residue modulo s*q, even if q divides s.
        assert units <= common * roots_one * len(squares)
        for d in square_divisors(i):
            if (d-C*i) % q:
                continue
            g = gcd(d, i)
            a, b = d//g, i//g
            h, rem = divmod(i, a*b)
            assert rem == 0 and d == h*a*a and i*i//d == h*b*b
            assert (a-C*b) % q == 0
            target = -d*pow(i, -1, s*q) % (s*q)
            assert target % (q*power) in lifts
            if target % t in squares:
                cases["compatible"] += 1
                if power > 1:
                    cases["free lifts"] += 1
            if a == C*b:
                assert d == C*i and (s-1) % C == 0
                cases["rigid"] += 1
            elif a > C*b:
                assert a >= q and (4*C*h*b*b-1) % q == 0
                assert 4*C*(h*b)**2 >= q+1 and h*b <= s
                cases["large a"] += 1
            else:
                assert C*b >= q and (4*h*a*a-C) % q == 0
                assert 4*(h*a)**2 >= q+C and h*a <= C*s
                cases["large b"] += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the assertions")
    counts = Counter()
    for base, C, q in [(12, 11, 43), (6, 5, 139), (14, 13, 467), (4, 3, 11)]:
        counts.update(test(base, C, q, 1200))
    assert all(counts[k] for k in ("rigid", "large a", "large b", "free lifts"))
    print("Checked 1,200 local moduli.", dict(counts))
