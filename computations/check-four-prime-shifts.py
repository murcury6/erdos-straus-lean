"""Check fixed-shift decompositions and quadratic certificates by two exact counts.

Run with Python 3.8 or later. The default range is a finite consistency
check; the growth estimates in the companion note have separate proofs.
"""
import argparse
from collections import Counter, defaultdict
from math import gcd, isqrt


def prime_table(limit):
    smallest = list(range(limit + 1))
    for q in range(2, isqrt(limit) + 1):
        if smallest[q] == q:
            for n in range(q*q, limit + 1, q):
                if smallest[n] == n:
                    smallest[n] = q
    return smallest


def factor(n, smallest):
    result = {}
    while n > 1:
        q = smallest[n]
        result[q] = result.get(q, 0) + 1
        n //= q
    return result


def divisors(exponents):
    ds = [1]
    for q, v in exponents.items():
        ds = [d*q**e for d in ds for e in range(v + 1)]
    return ds


def direct_pairs(p, c, T, factors):
    # (cy-N)(cz-N)=N². Choose the smaller factor D and retain exact pairs.
    N = p*T
    square_factors = {q: 2*v for q, v in factors.items()}
    square_factors[p] = 2
    pairs = set()
    for D in divisors(square_factors):
        if D <= N and (D + N) % c == 0:
            y, z = (N + D)//c, (N + N*N//D)//c
            assert T < y < z and 4*T*y*z == p*(T*y + T*z + y*z)
            pairs.add((y, z))
    return pairs


def channel_pairs(p, c, T, factors):
    # Coprime reduced denominator ratios (u,v) have uv|N. In Type II,
    # p is in the common multiplier; in Type I it is in the first ratio.
    N = p*T
    ds = divisors(factors)
    type_i, type_ii = set(), set()
    for u in ds:
        for v in ds:
            if T % (u*v) or gcd(u, v) != 1:
                continue
            if u <= v and (u + v) % c == 0:
                common = ((u+v)//c)*(N//(u*v))
                type_ii.add((common*u, common*v))
            a = p*u
            if (a+v) % c == 0:
                common = ((a+v)//c)*(T//(u*v))
                type_i.add(tuple(sorted((common*a, common*v))))
    return type_i, type_ii


def odd_character_conductors(factors):
    # Every quadratic character on an odd modulus is a product of the
    # Legendre characters of a subset of its distinct prime divisors.
    ds = [1]
    for q in factors:
        ds += [d*q for d in ds]
    return sorted(d for d in ds if d % 4 == 3)


def character(x, conductor_factors):
    result = 1
    for q in conductor_factors:
        residue = pow(x % q, (q-1)//2, q)
        if residue == 0:
            return 0
        result *= 1 if residue == 1 else -1
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=250000)
    args = parser.parse_args()
    shifts = (3, 7, 11, 15, 19, 27, 35, 39, 51, 55, 63, 75)
    if args.limit < max(shifts):
        parser.error("limit must cover the fixed shifts up to 75")
    smallest = prime_table(args.limit)
    totals = Counter()
    examples = {}
    counts = defaultdict(Counter)
    for c in shifts:
        conductors = odd_character_conductors(factor(c, smallest))
        character_factors = {d: tuple(factor(d, smallest)) for d in conductors}
        for p in range(1, args.limit + 1, 24):
            if p <= c or smallest[p] != p:
                continue
            T = (p+c)//4
            f = factor(T, smallest)
            direct = direct_pairs(p, c, T, f)
            type_i, type_ii = channel_pairs(p, c, T, f)
            if type_i & type_ii or direct != type_i | type_ii:
                raise AssertionError(("pair mismatch", p, c, direct, type_i, type_ii))
            if any((y % p == 0) == (z % p == 0) for y, z in type_i):
                raise AssertionError(("invalid Type I", p, c))
            if any(y % p or z % p for y, z in type_ii):
                raise AssertionError(("invalid Type II", p, c))
            certs = tuple(d for d in conductors if
                all(character(q, character_factors[d]) == 1 for q in f))
            if certs and direct:
                raise AssertionError(("false certificate", p, c, certs, direct))
            totals["inputs"] += 1
            totals["pairs"] += len(direct)
            if not direct:
                mode = ("uncertified" if not certs else "unique" if len(certs)==1 else "multiple")
                counts[c][mode] += 1
                if c == 51:
                    examples.setdefault(("51", certs), (p, p%840, T, f))
                    if p % 840 == 1 and len(certs) == 1:
                        examples.setdefault(("51/840", certs), (p, p%840, T, f))
                if not certs:
                    examples.setdefault(("uncertified", ()), (p, c, T, f))
    print(f"Checked p = 1 (mod 24), p <= {args.limit}, p > shift.")
    print(f"{totals['inputs']} fixed-shift prime inputs; {totals['pairs']} unordered "
          "strict completions; direct divisor and channel sets agree exactly.")
    print("Failures by number of certificates")
    print("shift    zero   one  multiple")
    for c in shifts:
        row = counts[c]
        print(f"{c:5} {row['uncertified']:7} {row['unique']:5} {row['multiple']:9}")
    for (kind, conductors), (p, r, T, f) in examples.items():
        if kind == "51/840":
            print(f"shift 51, p=1 mod 840, unique conductor {conductors[0]}: "
                  f"p={p}, T={T}, factorization={f}")
        elif kind == "uncertified":
            print(f"Failure with no quadratic certificate: shift={r}, p={p}, "
                  f"T={T}, factorization={f}")
        elif kind == "51" and len(conductors) == 2:
            print(f"shift 51, both certificates {conductors}: "
                  f"p={p}, p mod 840={r}, T={T}, factorization={f}")
    if args.limit >= 250000:
        assert ("51/840", (3,)) in examples and ("51/840", (51,)) in examples
        assert ("uncertified", ()) in examples


if __name__ == "__main__":
    main()
