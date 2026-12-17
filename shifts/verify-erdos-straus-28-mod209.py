"""Check the congruence proofs accompanying erdos-straus-28-mod209.txt."""

from math import gcd, isqrt


# Each pair gives the template and its parameters as printed in the proof.
ROWS = {
    1: ("II", 143, 9, 4),
    2: ("B", 13, 11),
    3: ("II", 143, 4, 3),
    4: ("B", 57, 143),
    5: ("II", 39, 1, 5),
    6: ("II", 39, 1, 2),
    7: ("D",),
    8: ("II", 39, 5, 1),
    9: ("II", 1287, 2, 7),
    10: ("II", 143, 1, 9),
    11: ("II", 39, 2, 1),
    12: ("I", 143, 19, 6),
}
FREE_AT_19 = {1, 2, 3, 5, 6, 8, 9, 10, 11}


def select(p):
    if p % 4 == 3:
        return ("split",)
    if p % 3 == 2:
        return ("II", 3, 1, 1)
    if p % 8 == 5:
        return ("I", 3, 1, 2)
    if p % 9 == 4:
        return ("II", 99, 5, 1)
    if p % 9 == 7:
        return ("I", 11, 1, 9)
    assert p % 72 == 1
    return ROWS[p % 13]


def quotient(a, b):
    q, r = divmod(a, b)
    assert r == 0, (a, b)
    return q


def check_conditions(r, step, row):
    """Check each modular prerequisite at r and on its entire step."""
    kind, *args = row
    if kind in ("I", "II"):
        m, u, a = args
        quotient(a * r + u, m)
        quotient(a * step, m)
        if kind == "I":
            quotient(r + m, 4 * u * a)
            quotient(step, 4 * u * a)
        else:
            quotient(m + 1, 4 * u * a)
    elif kind == "B":
        b, e = args
        quotient(r + e + 4 * b**2, 4 * b * e)
        quotient(step, 4 * b * e)
    elif kind == "D":
        quotient(r + 19, 52)
        quotient(step, 52)
        quotient(r**2 + 52, 19)
        quotient(step, 19)
    else:
        assert kind == "split"
        quotient(r + 1, 4)
        quotient(step, 4)


def denominators(p, row):
    kind, *args = row
    if kind in ("I", "II"):
        m, u, a = args
        v = quotient(a * p + u, m)
        if kind == "I":
            k = quotient(p + m, 4 * u * a)
            return k * a * u, k * u * v, k * a * v * p
        h = quotient(m + 1, 4 * u * a)
        return h * u * v, h * a * u * p, h * a * v * p
    if kind == "B":
        b, e = args
        a = quotient(p + e, 4 * b)
        c = quotient(a + b, e)
        return a * b, p * c * a, p * c * b
    if kind == "D":
        x = quotient(p + 19, 4)
        n = p * x
        return x, quotient(n + 13, 19), quotient(n + quotient(n**2, 13), 19)
    assert kind == "split"
    x = quotient(p + 1, 4)
    n = p * x
    return x, n + 1, n * (n + 1)


def prove_lift(r, step):
    row = select(r)
    check_conditions(r, step, row)
    # The cleared identity has degree at most seven in the lift parameter.
    for t in range(8):
        p = r + t * step
        x, y, z = denominators(p, row)
        assert min(x, y, z) > 0
        assert 4 * x * y * z == p * (x * y + x * z + y * z)
    # The first displayed denominator is affine in p in every row.
    x = denominators(r, row)[0]
    dx = denominators(r + step, row)[0] - x
    assert r < 4 * x and 2 * x < r
    assert 4 * dx >= step and 2 * dx <= step


def verify(step, accepts):
    count = 0
    for r in range(6, step, 11):
        if gcd(r, step) == 1 and accepts(r):
            prove_lift(r, step)
            count += 1
    return count


def check_factor_example():
    p = 26631721
    m_factors = (353, 6287)
    b_factors = (47, 519413)
    for prime in (p, *m_factors, *b_factors):
        assert all(prime % k for k in range(2, isqrt(prime) + 1))
    assert (p % 83160, p % 13, p % 19) == (20521, 12, 10)
    assert (p + 11) // 12 == m_factors[0] * m_factors[1]
    assert (11 * p + 1) // 12 == b_factors[0] * b_factors[1]
    assert [k % 11 for k in m_factors] == [1, 6]
    assert [k % 11 for k in b_factors] == [3, 4]

    r, s = 997, 371
    assert r % 143 == 139 and p + 143 == 72 * r * s
    x = 18 * r * s
    v = quotient(p + 2 * s, 143)
    y, z = x * v, 9 * r * p * v
    assert (x, y, z) == (6657966, 1239986245806, 44505347361378453)
    assert 4 * x * y * z == p * (x * y + x * z + y * z)
    assert p < 4 * x and 2 * x < p
    print("Composite shift 143 succeeds at 26631721 after both tests at 11 fail.")


def main():
    count = verify(72 * 11 * 13 * 19, lambda r: r % 19 == 9)
    assert count == 288
    print("p = 28 mod 209: every one of 288 reduced lifts has a proof.")

    count = verify(72 * 11 * 13, lambda r: r % 13 in FREE_AT_19)
    assert count == 216
    print("Nine classes mod 13, independent of 19: all 216 reduced lifts proved.")

    count = verify(72 * 11, lambda r: r % 72 != 1)
    assert count == 23
    print("p = 6 mod 11 and p != 1 mod 72: all 23 reduced lifts proved.")

    for old_residue in (20521, 68041):
        r, = (r for r in range(old_residue, 83160 * 19, 83160)
              if r % 19 == 9)
        assert r % 209 == 28 and r % 72 == 1
        print(f"Old residual {old_residue} mod 83160 gives {r} mod {83160 * 19}.")

    check_factor_example()


if __name__ == "__main__":
    main()
