"""Compare the closed two-gap probability with exhaustive finite CRT bounds."""

from fractions import Fraction


def valuation(n, q):
    assert n > 0
    e = 0
    while n % q == 0:
        e += 1
        n //= q
    return e


def probability(lag):
    a = valuation(lag, 7)
    b = valuation(lag, 13)
    coefficient = 81 if a == b else 64 if a < b else 34
    return Fraction(4, 5) - Fraction(coefficient, 455 * 91**min(a, b))


def main():
    depth = 3
    modulus = 91**depth
    top = 4 * 91**2
    # All endpoint classes except zero determine whether the two exponents agree.
    certain = {x for x in range(1, modulus)
               if valuation(x, 7) == valuation(x, 13) < depth}
    for lag in (1, 5, 7, 13, 49, 169, 91, 637, 1183, 8281):
        gap_residue = pow(3, 1 + 546 * lag, top * modulus)
        offset, remainder = divmod(gap_residue - 3, top)
        assert remainder == 0
        joint_count = sum((x + offset) % modulus in certain for x in certain)
        lower = Fraction(joint_count, modulus)
        unresolved = len({0, -offset % modulus})
        upper = lower + Fraction(unresolved, modulus)
        result = probability(lag)
        assert lower <= result <= upper
        print(f"lag {lag:4d}   {result}   finite interval [{lower}, {upper}]")
    print(f"Checked all {modulus:,} endpoint residues for each of ten lags.")


if __name__ == "__main__":
    main()
