"""Certify the Euler-product probabilities in structure/seven-count-fluctuations.txt."""

from fractions import Fraction
from math import isqrt


LIMIT = 1_000_000
SCALE = 10**22
EXPONENTS = (4, 13, 40)


def primes_through(limit):
    is_prime = bytearray([1]) * (limit + 1)
    is_prime[:2] = bytes(2)
    for q in range(2, isqrt(limit) + 1):
        if is_prime[q]:
            start = q * q
            is_prime[start::q] = bytes((limit - start) // q + 1)
    return (q for q in range(2, limit + 1) if is_prime[q])


def truncated_success(q):
    # 2v+1 is a power of three at v=0,1,4,13,40,121,... .
    if q == 2:
        # The first-denominator parameter already absorbs a factor 4.
        # On p=1 mod 4 the probability of exact valuation v is 2^(-v-1).
        return Fraction(3, 4) + sum(Fraction(1, 2**(v + 1)) for v in EXPONENTS)
    # At odd q the probability of v>=2 is 1/(q(q-1)); for v>=1,
    # the probability of the single valuation v is q^(-v).
    return 1 - Fraction(1, q * (q - 1)) + sum(Fraction(1, q**v) for v in EXPONENTS)


def multiply_factor(product, truncated):
    # The omitted local mass is bounded by the geometric tail starting
    # at exponent 121, at most 2/2^121. Two shifts omit at most twice
    # that mass. One grid step more than upper rounding covers both.
    assert 4 * SCALE < 2**121
    lower = (truncated.numerator * SCALE) // truncated.denominator
    upper = min(SCALE, lower + 2)
    assert 0 < lower <= upper
    low_product, high_product = product
    return low_product * lower // SCALE, (high_product * upper + SCALE - 1) // SCALE


def finish(product, shifts):
    # For q>LIMIT the local failure probability is at most shifts/(q(q-1)).
    # Summing over all integers q>LIMIT gives exactly shifts/LIMIT.
    low, high = product
    return Fraction(low * (LIMIT - shifts), SCALE * LIMIT), Fraction(high, SCALE)


def decimal_bound(value, upward, places=11):
    scale = 10**places
    value = value * scale
    integer = (value.numerator + (value.denominator - 1 if upward else 0)) // value.denominator
    whole, fractional = divmod(integer, scale)
    return f"{whole}.{fractional:0{places}d}"


def main():
    published = {
        "C_plus": ("0.7693112", "0.7693121"),
        "C_minus": ("0.7910646", "0.7910655"),
        "C": ("0.9634896", "0.9634907"),
        "K": ("0.9277314", "0.9277334"),
    }
    products = {name: (SCALE, SCALE) for name in published}
    for q in primes_through(LIMIT):
        success = truncated_success(q)
        if q != 7:
            sign = "C_plus" if q % 7 in (1, 2, 4) else "C_minus"
            products[sign] = multiply_factor(products[sign], success)
        if q % 3 == 1:
            products["C"] = multiply_factor(products["C"], success)
            # At gaps 3 and 27 the bad local classes are disjoint:
            # a split q would otherwise divide their difference, 24.
            products["K"] = multiply_factor(products["K"], 2 * success - 1)

    certified = {}
    for name, product in products.items():
        lo, hi = certified[name] = finish(product, 2 if name == "K" else 1)
        lower_claim, upper_claim = map(Fraction, published[name])
        assert lower_claim < lo <= hi < upper_claim, name
        print(f"{name}: [{decimal_bound(lo, False)}, {decimal_bound(hi, True)}]")

    # Conditional frequencies use d_7=1-c_7 and C^(7)=C/c_7.
    lower_c7 = truncated_success(7)
    upper_c7 = lower_c7 + Fraction(7, 6 * 7**121)
    lower_c, upper_c = certified["C"]
    lower_c_without_7, upper_c_without_7 = lower_c / upper_c7, upper_c / lower_c7
    balanced = lower_c_without_7 * (2 * lower_c7 - 1), upper_c_without_7 * (2 * upper_c7 - 1)
    assert Fraction("0.940405") < balanced[0] <= balanced[1] < Fraction("0.940415")
    assert Fraction("0.986565") < lower_c_without_7 <= upper_c_without_7 < Fraction("0.986575")
    assert ((1 - upper_c7) * lower_c_without_7) ** 2 > Fraction("0.00053")
    assert certified["K"][1] < lower_c**2
    print("Verified both conditional frequencies, the variance bound and negative correlation.")


if __name__ == "__main__":
    main()
