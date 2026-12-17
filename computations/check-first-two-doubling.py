"""Check strict Type I and Type II doubling at the first two positions for 4/p.

Run from any directory with Python 3.8 or later. The optional --limit sets the
largest sampled prime. Pair enumeration is independent of the character formulas.
"""

import argparse
from collections import Counter
from math import prod
from pathlib import Path
from runpy import run_path

helpers = run_path(str(Path(__file__).with_name("check-four-prime-shifts.py")))
prime_table = helpers["prime_table"]
factor = helpers["factor"]
divisors = helpers["divisors"]


def direct_counts(p, x, factors):
    """Recover all sorted strict pairs from the smaller factor of (px)^2."""
    gap = 4*x-p
    n = p*x
    exponents = {q: 2*v for q, v in factors.items()}
    exponents[p] = 2  # x < p for all sampled positions.
    count_i = count_ii = 0
    for d in divisors(exponents):
        if d >= n:
            continue  # The middle factor d=n gives y=z.
        y, rem_y = divmod(n+d, gap)
        z, rem_z = divmod(n+n*n//d, gap)
        if rem_y or rem_z or not x < y < z:
            continue
        assert 4*x*y*z == p*(x*y+x*z+y*z)
        multiples = int(y % p == 0) + int(z % p == 0)
        assert multiples in (1, 2)
        if multiples == 1:
            count_i += 1
        else:
            count_ii += 1
    return count_i, count_ii


def weight(factors, modulus, classes):
    return prod(2*v+1 for q, v in factors.items() if q % modulus in classes)


def check_gap_three(p, factors, count_i, count_ii):
    total = prod(2*v+1 for v in factors.values())
    bias = weight(factors, 3, (1,))
    assert 2*count_i+bias == total, p
    assert 2*count_ii-count_i == (0 if p % 3 == 1 else bias), p


def check_gap_five(p, factors, count_i, count_ii):
    residue = p % 5
    core = weight(factors, 5, (1,))
    gain = weight(factors, 5, (4,))
    odd_part = prod(q for q, v in factors.items() if q % 5 in (2, 3) and v % 2)
    difference = count_i-2*count_ii
    if residue == 1:
        assert difference == 0, p
    elif residue == 4:
        assert odd_part % 5 in (1, 4), p
        assert abs(difference) == core, p
        assert difference == (core if odd_part % 5 == 1 else -core), p
    else:
        assert odd_part % 5 in (2, 3), p
        assert 2*difference in (core*(gain-1), core*(gain+1)), p
        expected = core*(gain-1) if odd_part % 5 == residue else core*(gain+1)
        assert 2*difference == expected, p


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=250_000)
    limit = parser.parse_args().limit
    if limit < 11:
        parser.error("--limit must be at least 11")
    smallest = prime_table(limit)
    joint = Counter()
    errors = Counter()
    gaps = Counter()
    both_positive = 0
    for p in range(11, limit+1, 2):
        if smallest[p] != p:
            continue
        flags = []
        seconds = []
        for j in (1, 2):
            x = p//4+j
            gap = 4*x-p
            factors = factor(x, smallest)
            count_i, count_ii = direct_counts(p, x, factors)
            doubled = count_i == 2*count_ii
            if gap == 1:
                assert count_i == 2*count_ii+1, p
                predicted = False
            elif gap == 3:
                check_gap_three(p, factors, count_i, count_ii)
                predicted = p % 3 == 1
            elif gap == 5:
                check_gap_five(p, factors, count_i, count_ii)
                predicted = p % 5 == 1
            else:
                assert gap == 7
                predicted = p % 7 in (1, 2, 4)
                if any(q % 7 in (2, 4) and v == 1 for q, v in factors.items()):
                    assert doubled == predicted, p
            if doubled != predicted:
                direction = "extra doubling" if doubled else "missing doubling"
                errors[gap, direction] += 1
            gaps[gap] += 1
            flags.append(doubled)
            seconds.append(count_ii)
        joint[tuple(flags)] += 1
        if all(flags) and min(seconds) >= 1:
            both_positive += 1

    population = sum(joint.values())
    print(f"Finite enumeration: all {population} primes 7 < p <= {limit}; "
          f"{sum(gaps.values())} prescribed first denominators.")
    print("Position 1 doubles | Position 2 doubles | observed count | "
          "observed share | theoretical limiting share")
    for pattern, expected in [((True, True), "1/8"), ((True, False), "1/8"),
                              ((False, True), "1/4"), ((False, False), "1/2")]:
        count = joint[pattern]
        labels = ["yes" if flag else "no" for flag in pattern]
        print(f"{labels[0]:>18} | {labels[1]:>18} | {count:14d} | "
              f"{count/population:14.6f} | {expected}")
    for j, expected in [(0, "1/4"), (1, "3/8")]:
        count = sum(v for key, v in joint.items() if key[j])
        print(f"Position {j+1}: {count} exact doublings, finite share "
              f"{count/population:.6f}; limiting share {expected}.")
    print(f"Both positions double with a positive Type II count: {both_positive}.")
    print("Finite disagreements with the residue-class predictor")
    for gap in sorted(gaps):
        print(f"gap {gap}: {gaps[gap]} inputs, {errors[gap, 'extra doubling']} "
              f"extra doublings, {errors[gap, 'missing doubling']} missing doublings")


if __name__ == "__main__":
    main()
