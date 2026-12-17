"""Compare the divisor law with an independent direct enumeration of y and z."""

from math import gcd, isqrt


def divisors(n):
    lower = [d for d in range(1, isqrt(n) + 1) if n % d == 0]
    return sorted(set(lower) | {n // d for d in lower})


def direct_counts(k, p, x, s):
    n, first, h = s * p, s * x, k * x - p
    one, both = [], []
    for y in range(first + 1, (2 * n * x - 1) // h + 1):
        remainder = h * y - n * x
        if remainder <= 0:
            continue
        z, excess = divmod(n * x * y, remainder)
        if excess == 0 and y < z and z % n == 0:
            (both if y % n == 0 else one).append((y, z))
    return one, both


def one_by_divisors(k, p, x, s):
    n, h = s * p, k * x - p
    result = []
    for e in divisors(n * x * x):
        if e > x and (e + x) % h == 0 and x * x % e:
            t = (e + x) // h
            y, remainder = divmod(n * x * t, e)
            assert remainder == 0
            result.append((y, n * t))
    return sorted(result)


def strip_three(n):
    while n % 3 == 0:
        n //= 3
    return n


def verify():
    cases = 0
    for p in range(2, 32):
        for k in range(2, 10):
            for x in range(1, p + 1):
                h = k * x - p
                if not (0 < h <= p and gcd(x, h) == 1):
                    continue
                base_one, base_both = direct_counts(k, p, x, 1)
                for s in range(1, 9):
                    one, both = direct_counts(k, p, x, s)
                    assert one == one_by_divisors(k, p, x, s)
                    assert both == [(s * y, s * z) for y, z in base_both]
                    assert [(y, z) for y, z in one if y % s == 0] == [
                        (s * y, s * z) for y, z in base_one]
                    cases += 1
    for s in (1, 2, 3, 6, 12, 30, 60):
        one, both = direct_counts(4, 13, 4, s)
        print(f"s={s:2d}  largest only={len(one):2d}  both={len(both):2d}")
    for s in range(1, 4097):
        ds = divisors(208 * strip_three(s))
        a = sum(d % 3 == 2 for d in ds) - 2
        assert a == len(one_by_divisors(4, 13, 4, s))
        assert (a == 2) == (strip_three(s) == 1)
        assert 2 * len(ds) <= 5 * (a + 2)
        assert 2 * (a + 2) <= len(ds)
    print(f"{cases} input and scale combinations passed.")
    print("The exact-doubling criterion and divisor bounds passed for scales 1 through 4096.")


if __name__ == "__main__":
    verify()
