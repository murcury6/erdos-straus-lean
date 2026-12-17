"""Check the binary exception families and extremal signed-sum profiles."""

from collections import Counter
from itertools import product
from math import comb, gcd, isqrt


def smallest_prime_factors(limit):
    table = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if table[p] == p:
            for n in range(p * p, limit + 1, p):
                if table[n] == n:
                    table[n] = p
    return table


def factor(n, smallest):
    result = []
    while n > 1:
        p = smallest[n]
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        result.append((p, exponent))
    return result


def is_binary_by_divisors(n, smallest):
    common = gcd(9, n)
    a, b = 9 // common, n // common
    divisors = [1]
    for p, exponent in factor(b, smallest):
        divisors = [d * p**j for j in range(2 * exponent + 1) for d in divisors]
    return any((d + b) % a == 0 for d in divisors)


def nine_family(n, smallest):
    if n % 9 == 0:
        return "represented"
    if n % 3 == 0:
        primes = factor(n // 3, smallest)
        return "3A" if all(p % 3 == 1 for p, _ in primes) else "represented"
    primes = factor(n, smallest)
    if all(p % 3 == 1 for p, _ in primes):
        return "A"
    if all(p % 9 in (1, 2, 5) for p, _ in primes):
        marked = sum(e for p, e in primes if p % 9 in (2, 5))
        if marked in (1, 2):
            return f"B{marked}"
    return "represented"


def check_nine(limit):
    smallest = smallest_prime_factors(limit)
    counts = Counter()
    for n in range(1, limit + 1):
        family = nine_family(n, smallest)
        if is_binary_by_divisors(n, smallest) != (family == "represented"):
            raise ArithmeticError(f"Disagreement at 9/{n}, family {family}")
        counts[family] += 1
    detail = ", ".join(f"{family}={counts[family]}" for family in ("A", "3A", "B1", "B2"))
    failures = limit - counts["represented"]
    print(f"9/n, 1 <= n <= {limit}: {failures} exceptions ({detail}), "
          f"{counts['represented']} represented, zero disagreements.")


def check_profiles(moduli):
    elements = list(product(*(range(m) for m in moduli)))
    size = len(elements)
    index = {v: i for i, v in enumerate(elements)}
    add = [[index[tuple((x + y) % m for x, y, m in zip(v, w, moduli))]
            for w in elements] for v in elements]
    neg = [row.index(0) for row in add]
    directions = [x for x in range(1, size) if x <= neg[x]]
    targets = [x for x in directions if neg[x] == x]
    generators = []
    for x in directions:
        orbit, y = set(), 0
        while y not in orbit:
            orbit.add(y)
            y = add[y][x]
        if len(orbit) == size:
            generators.append(x)

    depth = size // 2 - 1
    counts = Counter()
    misses = {e: Counter() for e in targets}
    extremal = {e: set() for e in targets}

    def visit(profile, start, support):
        length = len(profile)
        counts[length] += 1
        missing = [e for e in targets if e not in support]
        if missing and all(any(add[g][s] not in support for s in support) for g in range(1, size)):
            for e in missing:
                misses[e][length] += 1
                if length == depth:
                    extremal[e].add(profile)
        if length < depth + 1:
            for i in range(start, len(directions)):
                x = directions[i]
                larger = support | {add[x][s] for s in support} | {add[neg[x]][s] for s in support}
                visit(profile + (x,), i, larger)

    visit((), 0, {0})
    expected = {(g,) * depth for g in generators}
    for length in range(depth + 2):
        if counts[length] != comb(len(directions) + length - 1, length):
            raise ArithmeticError(f"Profile enumeration incomplete at {moduli}, length {length}")
    label = " x ".join(f"C{m}" for m in moduli)
    print(f"{label}: {len(directions)} inverse classes, {counts[depth]} unordered profiles "
          f"at length {depth}, {counts[depth + 1]} at length {depth + 1}.")
    for e in targets:
        if extremal[e] != expected or misses[e][depth + 1]:
            raise ArithmeticError(f"Extremal profile mismatch for {label}, target {elements[e]}")
        last = max(misses[e])
        winning = [elements[x] for x in sorted(generators)]
        print(f"  target {elements[e]}: {len(extremal[e])} extremal misses, "
              f"uniform generator directions {winning}, "
              f"{misses[e][depth + 1]} misses at length {depth + 1}; "
              f"largest aperiodic miss length {last} ({misses[e][last]} profiles).")


if __name__ == "__main__":
    check_nine(100_000)
    for moduli in ((6,), (10,), (18,), (2, 4)):
        check_profiles(moduli)
