"""Check the first attainable divisor-sum normalization and two exact gaps."""

from fractions import Fraction
from math import gcd, isqrt, lcm, prod


def is_prime_by_trial(n):
    return n >= 2 and all(n % q for q in range(2, isqrt(n) + 1))


def triples(total, allowed):
    """Enumerate sorted triples of the allowed positive integers, with repetition."""
    choices = set(allowed)
    for i, a in enumerate(allowed):
        if 3*a > total:
            break
        for b in allowed[i:]:
            c = total - a - b
            if c < b:
                break
            if c in choices:
                yield a, b, c


def compatible_triples(offset, modulus):
    """Divisor sums attainable by arbitrarily large primes p=1 modulo modulus."""
    if modulus % 5:
        raise ValueError("The parent must be a multiple of 5")
    total = 5*offset + 4
    allowed = [d for d in range(1, total - 1)
               if gcd(total, d) == 1 and (offset + 1) % gcd(d, modulus // 5) == 0]
    return list(triples(total, allowed))


def certify_prime(n, factors, base):
    """Use the squarefree known factor F of n-1 and one order witness."""
    factor = prod(factors)
    if (n - 1) % factor or factor*factor <= n or pow(base, n - 1, n) != 1:
        raise ArithmeticError("Failed the known-factor or Fermat check")
    for q in factors:
        if gcd(pow(base, (n - 1) // q, n) - 1, n) != 1:
            raise ArithmeticError(f"Failed the order check for {q}")


def check_shape(p, x, coefficients, normalized):
    scale = gcd(*coefficients)
    primitive = [v // scale for v in coefficients]
    total = sum(Fraction(1, v) for v in primitive)
    s, t = total.numerator, total.denominator
    d = 5*x - p
    if not (d > 0 and s % d == 0 and gcd(d, p) == 1 and (p + d) % (5*t) == 0):
        raise ArithmeticError("The primitive coefficient class failed")
    if scale != (s // d) * (x // t) or normalized != (s == d and t == lcm(*primitive)):
        raise ArithmeticError("The primitive scale or normalization test failed")


def check_gap(p, offset, ell, divisors):
    """Verify a genuine tuple at the first x and the first normalized offset."""
    x0 = (p + 4) // 5
    if 5*x0 != p + 4 or (x0 + 3) % (4*ell) or (ell + 1) % 3:
        raise ArithmeticError("Invalid witness at the first unmarked denominator")
    b = (x0 + 3) // 4
    k = (ell + 1) // 3
    unnormalized = (x0, p*b, p*k*x0*(b // ell), p*k*x0*b)
    if sum(Fraction(1, d) for d in unnormalized) != Fraction(5, p):
        raise ArithmeticError("The first four reciprocals have the wrong sum")
    check_shape(p, x0, [d // p for d in unnormalized[1:]], False)

    for j in range(offset):
        total = 5*j + 4
        allowed = [d for d in range(1, total - 1) if (x0 + j) % d == 0]
        if next(triples(total, allowed), None) is not None:
            raise ArithmeticError(f"Found an earlier normalized triple at j={j}")

    x = x0 + offset
    if sum(divisors) != 5*offset + 4 or any(x % d for d in divisors):
        raise ArithmeticError("Invalid final divisor sum")
    normalized = (x, *(p*(x // d) for d in divisors))
    if sum(Fraction(1, d) for d in normalized) != Fraction(5, p):
        raise ArithmeticError("The normalized four reciprocals have the wrong sum")
    check_shape(p, x, [d // p for d in normalized[1:]], True)


if __name__ == "__main__":
    primes = [q for q in range(2, 500) if is_prime_by_trial(q)]
    factors = [q for q in primes if q >= 101]
    parent = 18918900 * prod(primes)

    for j in range(55):
        if compatible_triples(j, parent):
            raise ArithmeticError(f"Unexpected compatible triple at j={j}")
    if compatible_triples(55, parent) != [(7, 16, 256)]:
        raise ArithmeticError("Unexpected triples at j=55")
    p = 1 + 61619061*parent
    certify_prime(p, factors, 2)
    certify_prime((p + 4) // 5, factors, 2)
    check_gap(p, 55, 503, (7, 16, 256))
    print("Checked all 55 excluded offsets and the unique triple at 55.")
    print("Certified the 222-digit prime and its prime first denominator.")

    c, offset, ell = 613, 123, 641
    if not (is_prime_by_trial(c) and is_prime_by_trial(ell) and c == 5*offset - 2):
        raise ArithmeticError("Invalid parameters for the second example")
    small_lcm = lcm(*(d for d in range(1, 5*offset) if d % c))
    refined_parent = lcm(parent, 20, 5*small_lcm)
    p = 1 + 9432301*refined_parent
    if (p + 6) % c or (p + 19) % ell:
        raise ArithmeticError("The second prime is outside the required classes")
    certify_prime(p, factors, 5)
    check_gap(p, offset, ell, (2, 4, c))
    print("Certified the 272-digit prime and its exact gap of 123.")
