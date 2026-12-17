"""Regression checks for the two exceptions in isolated-multiplier-exponent.md.

The sweep tests necessary congruences at q by factoring i². The six
fixed examples also have actual prime inputs p and successful competing
multipliers. Neither part estimates an asymptotic density.
"""

from collections import Counter
from math import isqrt


def prime(n):
    return n >= 2 and all(n % t for t in range(2, isqrt(n) + 1))


def square_divisors(n):
    """List all divisors of n² using trial division of n."""
    divisors = [1]
    t = 2
    while t * t <= n:
        if n % t == 0:
            exponent = 0
            while n % t == 0:
                n //= t
                exponent += 1
            divisors = [d * t**a for d in divisors for a in range(2 * exponent + 1)]
        t += 1
    if n > 1:
        divisors = [d * factor for d in divisors for factor in (1, n, n * n)]
    return divisors


def check_divisor(r, c, k, q, s, d):
    """Check the classification from a divisor passing the test at q."""
    C = c * k
    Q = q - 1
    assert q > 2 * C * s and (s * q + 1) % 4 == 0
    assert 0 < r < c and (r * q + 1) % (4 * C) == 0
    i = (s * q + 1) // 4
    assert i**2 % d == 0 and (d - C * i) % q == 0
    e = i**2 // d
    u, rem_u = divmod(4 * d - C, q)
    v, rem_v = divmod(4 * C * e - 1, q)
    assert rem_u == rem_v == 0 and min(u, v) > 0
    defect = C * s**2 - u * v
    assert defect >= 0 and defect * q == u + C * v - 2 * C * s
    if defect == 0:
        assert d == C * i and i % C == 0
        if s < c:
            assert s == r
        return "rigid", u, v, defect

    a = min(u, C * v)
    assert 0 < a < C * s
    assert defect * (a * q + C) == (C * s - a)**2
    assert a * defect * Q <= C**2 * s**2
    assert (defect + r * u) % c == 0
    assert ((C * s - a)**2 // defect - C) == q * a
    if a == u:
        assert 2 * r * a >= c or 2 * defect >= c
    else:
        assert a % c == 0

    branch = "u" if a == u else "Cv"
    if k**2 * s**2 >= Q or 2 * r * c * k**2 * s >= Q:
        return "size-bound-unavailable-" + branch, u, v, defect

    # Test the extra hypotheses of §5 separately from the identities of §3.
    assert a * defect < c**2
    if a == u:
        assert u % c and defect % c
        w = (defect + r * u) // c
        assert 0 < w < s and w * Q <= 2 * r * c * k**2 * s**2
        assert (k * s**2 - w) % u == 0
        assert (r * k * s - w)**2 % defect == 0
        recovered_c = (defect + r * u) // w
        assert recovered_c == c
        recovered_q = ((recovered_c * k * s - u)**2 // defect - recovered_c * k) // u
        assert recovered_q == q
    else:
        assert defect * (v * q + 1) == C * (s - v)**2
        assert v == r and s != r and defect < c
        assert k * (s - r)**2 % ((r * q + 1) // c) == 0
    return branch, u, v, defect


def check_completion(p, i, d):
    """Recover both denominators and verify the original equation over integers."""
    g = 4 * i - 1
    x = p * i
    assert 0 < g < p and x**2 % d == 0
    y, rem_y = divmod(x + d, g)
    z, rem_z = divmod(x + x**2 // d, g)
    assert rem_y == rem_z == 0 and min(x, y, z) > 0
    assert 4 * x * y * z == p * (x * y + x * z + y * z)


def examples():
    # r=1. The first two cases have s=c, outside the strict s<c window.
    # The two q=683 cases exercise different branches at the same s.
    cases = [
        # c, k, q, s, d, p, u, v, defect
        (5, 1, 139, 5, 36, 65881, 1, 121, 4),
        (13, 1, 467, 13, 256036, 1495321, 2193, 1, 4),
        (7, 1, 83, 5, 64, 178609, 3, 57, 4),
        (19, 1, 683, 13, 1200, 2756569, 7, 457, 12),
        (19, 1, 683, 13, 547600, 4477729, 3207, 1, 4),
        (41, 3, 24107, 29, 623401024, 257366209, 103439, 1, 4),
    ]
    for c, k, q, s, d, p, u, v, defect in cases:
        assert prime(c) and prime(q) and prime(p)
        assert p % 840 in {1, 121, 169, 289, 361, 529}
        assert (p + c * k) % q == 0
        j, i = (q + 1) // 4, (s * q + 1) // 4
        assert j < i and d in square_divisors(i)
        result = check_divisor(1, c, k, q, s, d)
        assert result[1:] == (u, v, defect)
        check_completion(p, j, c * k * j)
        check_completion(p, i, d)
        print(f"p={p}, q={q}, j={j}, i={i}, branch={result[0]}, defect={defect}")


def sweep():
    cs = [c for c in range(3, 102, 2) if prime(c)]
    counts = Counter()
    tested = 0
    for q in range(3, 6001, 2):
        if not prime(q):
            continue
        for c in cs:
            if q <= 2 * c:
                continue
            r = (-pow(q, -1, c)) % c
            for k in (1, 3, 5):
                C = c * k
                if (r * q + 1) % (4 * C):
                    continue
                for s in range(r % 4, min(c, (q - 1) // (2 * C) + 1), 4):
                    i = (s * q + 1) // 4
                    tested += 1
                    for d in square_divisors(i):
                        if ((q - C) * i + d) % q == 0:
                            branch, *_ = check_divisor(r, c, k, q, s, d)
                            counts[branch] += 1
    assert tested == 27137
    assert counts == {
        "rigid": 3889,
        "u": 12,
        "Cv": 17,
        "size-bound-unavailable-u": 92,
        "size-bound-unavailable-Cv": 5,
    }
    print(f"Swept {tested} parameter tuples. Counts by passing divisor: {dict(counts)}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks are enabled")
    examples()
    sweep()

