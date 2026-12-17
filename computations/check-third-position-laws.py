"""Enumerate strict solutions at the third candidate and verify the marked gap-nine identities."""

import argparse
from collections import Counter
from math import gcd, prod
from pathlib import Path
from runpy import run_path


helpers = run_path(str(Path(__file__).with_name("check-first-two-doubling.py")))
prime_table = helpers["prime_table"]
factor = helpers["factor"]
direct_counts = helpers["direct_counts"]


def check(limit, run_length):
    smallest = prime_table(limit)
    tally = Counter()
    joint = Counter()
    first_run = {}
    for p in range(13, limit + 1, 2):
        if smallest[p] != p:
            continue
        base = p // 4
        counts = {}

        def count(position):
            if position not in counts:
                x = base + position
                factors = factor(x, smallest)
                counts[position] = direct_counts(p, x, factors)
            return counts[position]

        i, ii = count(3)
        doubles = i == 2*ii
        tally["all"] += 1
        tally["all_doubles"] += doubles
        if p % 4 == 3:
            factors = factor(base + 3, smallest)
            marked = any(q > 9 and q % 9 == 4 and e == 1 for q, e in factors.items())
            positive_gcd = i < 2*ii and gcd(i, ii) == 2*ii-i
            if marked:
                bias = prod(2*e+1 for q, e in factors.items() if q % 3 == 1)
                tau = prod(2*e+1 for e in factors.values())
                assert 6*i + bias == tau, (p, i, ii)
                assert 3*(2*ii-i) == (0 if p % 3 == 1 else bias), p
                assert doubles == (p % 3 == 1), p
                assert positive_gcd == (p % 3 == 2), p
            tally["branch"] += 1
            tally["doubles"] += doubles
            tally["positive_gcd"] += positive_gcd
            tally["marked"] += marked
            tally["extra"] += doubles and p % 3 != 1
            tally["missed"] += not doubles and p % 3 == 1
            sec_i, sec_ii = count(2)
            joint[sec_i == 2*sec_ii, doubles] += 1

        if p % 4 == 1:
            run = []
            for j in range(1, min(run_length, p - base - 1) + 1):
                a, b = count(j)
                if b == 0 or a != 2*b:
                    break
                run.append((a, b))
                first_run.setdefault(j, (p, list(run)))
    return tally, joint, first_run


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=250_000)
    parser.add_argument("--run-length", type=int, default=8)
    args = parser.parse_args()
    if args.limit < 13 or args.run_length < 1:
        parser.error("--limit must be at least 13 and --run-length must be positive")
    tally, joint, runs = check(args.limit, args.run_length)
    print(f"Third-position doubling at primes 11 < p <= {args.limit}: "
          f"{tally['all_doubles']}/{tally['all']}.")
    print(f"On p = 3 mod 4: {tally['doubles']}/{tally['branch']} double, "
          f"{tally['positive_gcd']} have positive imbalance equal to the gcd.")
    print(f"Checked the exact count identities on all {tally['marked']} marked primes. "
          f"The residue rule missed {tally['extra']} actual doublings and "
          f"predicted {tally['missed']} doublings that did not occur.")
    print("Second and third outcomes on p = 3 mod 4 (observed count, limiting share):")
    for s in (True, False):
        for t in (True, False):
            print(s, t, joint[s, t], "1/8" if s else "3/8")
    print("First prime p > 11 found with positive doubling at every initial position:")
    for length, (p, run) in runs.items():
        print(length, p, run)
