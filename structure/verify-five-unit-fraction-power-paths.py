"""Check the four prime-power lifts for 5/n, starting at 300 times 499#.

Run with Python 3.9 or newer. A row gives a direct denominator D and an
ordered path (u1,u2,u3) in an expansion of 5/q² into four unit fractions.
The direct contribution to 5/n is q²/(Dn). Put C=5-q²/D and reduce the
potential g from 1 to 0 in steps q²/(C*u). An edge from g to h contributes
q²/[u*(1+g*(n-1))*(1+h*(n-1))]. This is C/(n-1) times the difference
1/(1+h*(n-1))-1/(1+g*(n-1)), so the three edges sum to C/n.

All four denominators are positive for n >= 1. Their degrees are at most
two, so exact integral values at three consecutive points of a progression
prove integrality throughout it by finite differences. Each reverse path
is checked separately. The starting modulus is an input theorem.
"""

from fractions import Fraction
from math import isqrt, lcm, prod


# At n=1+base*t, each listed path covers t=residue mod q; its reverse
# covers -residue. Repeated entries denote separate unit fractions.
LIFTS = [
    (3, 9, [(1, 18, (18, 3, 9))]),
    (3, 513, [(1, 2772, (132, 2, 21))]),
    (7, 14, [
        (1, 147, (147, 12, 196)),
        (2, 147, (294, 14, 49)),
        (3, 490, (420, 12, 70)),
    ]),
    (7, 45864, [
        (1, 10094, (35, 515, 14)),
        (2, 12495, (1666, 10, 735)),
        (3, 60515, (532, 10, 6916)),
    ]),
]


def check_path(q, base, residue, direct, path):
    square = q * q
    flow = 5 - Fraction(square, direct)
    if len(path) != 3 or min(direct, *path) <= 0 or flow <= 0:
        raise ValueError("Invalid path parameters")
    nodes = [Fraction(1)]
    for u in path:
        nodes.append(nodes[-1] - Fraction(square, u) / flow)
    if nodes[-1] != 0:
        raise ArithmeticError("The four starting fractions do not sum to 5/q²")

    for k in range(3):
        n = 1 + base * (residue + q * k)
        denominators = [Fraction(direct * n, square)]
        for u, g, h in zip(path, nodes, nodes[1:]):
            denominators.append(Fraction(u, square)
                                * (1 + g * (n - 1)) * (1 + h * (n - 1)))
        if any(y <= 0 or y.denominator != 1 for y in denominators):
            raise ArithmeticError(f"Failed integrality at q={q}, n={n}")
        if sum(1 / y for y in denominators) != Fraction(5, n):
            raise ArithmeticError(f"Failed identity at q={q}, n={n}")


def check_six_binary_lifts(modulus):
    """Check five-term identities for n=1+base*t at every odd t."""
    # (c,a,b) denotes the denominator c(1+a*t)(1+b*t).
    quarter = Fraction(1, 4)
    third = Fraction(1, 3)
    rows = {
        48: [(2, 48, 44), (8, 44, 43), (quarter, 43, 11),
             (3*quarter, 11, third), (24, third, 0)],
        288: [(3, 288, 271), (quarter, 271, 67), (1, 67, 16),
              (3, 288, 16), (3, 16, 0)],
        192: [(3, 192, 181), (quarter, 181, 49), (1, 49, 16),
              (6, 192, 16), (2, 16, 0)],
    }
    for base, factors in rows.items():
        if modulus % base or (modulus // base) % 2 == 0:
            raise ArithmeticError(f"Base {base} must divide the parent with odd quotient")
        # Integrality propagates after three samples by finite differences.
        # Clearing the reciprocal identity gives degree <= 10, so eleven
        # distinct samples also prove equality of the rational functions.
        for t in range(1, 22, 2):
            n = 1 + base*t
            values = [c*(1+a*t)*(1+b*t) for c, a, b in factors]
            if any(v <= 0 or v.denominator != 1 for v in values):
                raise ArithmeticError(f"Nonintegral denominator at n={n}")
            if sum(Fraction(1, v) for v in values) != Fraction(6, n):
                raise ArithmeticError(f"Failed six-over-n identity at n={n}")
        modulus *= 2
    return modulus


def main():
    primes = [p for p in range(2, 500)
              if all(p % d for d in range(2, isqrt(p) + 1))]
    parent = 300 * prod(primes)
    modulus = parent
    for q, base, rows in LIFTS:
        if modulus % base:
            raise ArithmeticError(f"The incoming modulus does not contain {base}")
        covered = set()
        for residue, direct, path in rows:
            check_path(q, base, residue, direct, path)
            check_path(q, base, q - residue, direct, path[::-1])
            covered.update((residue, q - residue))
        if covered != set(range(1, q)):
            raise ArithmeticError(f"Missing child residue at base {base}")
        modulus = lcm(modulus, q * base)
        print(f"Base {base}, checked {len(covered)} child residues modulo {q}.")

    if modulus != 441 * parent or modulus % 81 or modulus % 343:
        raise ArithmeticError("Unexpected final modulus")
    print(f"Multiplier of 300 times 499#: {modulus // parent}")
    print(f"Modulus for a possible exception at 5/n: {modulus}")
    six_modulus = check_six_binary_lifts(6 * modulus)
    if six_modulus != 48 * modulus:
        raise ArithmeticError("Unexpected six-over-n modulus")
    print(f"Modulus for a possible exception at 6/n: {six_modulus}")


if __name__ == "__main__":
    main()
