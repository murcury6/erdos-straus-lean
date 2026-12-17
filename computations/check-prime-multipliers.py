"""Check the prime-multiplier criterion independently and print exact witnesses."""

from fractions import Fraction
from math import isqrt


def primes_to(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit - p*p) // p + 1)
    return (p for p in range(2, limit + 1) if sieve[p])


def witness(k, p, j):
    gap, prescribed = k*j - 1, p*j
    n = prescribed
    if gap % p == 0:
        gap, n = gap // p, j
    for small in range(1, j + 1):
        if j*j % small:
            continue
        for d in (small, j*j // small):
            if (n + d) % gap == 0:
                y, z = (n + d) // gap, (n + n*n // d) // gap
                assert Fraction(k, p) == sum(Fraction(1, x) for x in (prescribed, y, z))
                return (prescribed, y, z)
    return None


def direct(k, p, j):
    # For g/n = 1/y+1/z, ordering y<=z bounds y between n/g and 2n/g.
    g, n = k*j - 1, p*j
    return any(n*y % (g*y - n) == 0 for y in range(n//g + 1, 2*n//g + 1))


def main():
    checked = divisible = 0
    for p in primes_to(400):
        for k in range(4, 10):
            for j in range(1, 36):
                assert bool(witness(k, p, j)) == direct(k, p, j), (k, p, j)
                checked += 1
                divisible += (k*j - 1) % p == 0
    print(f"{checked} divisor tests agree with direct searches, including {divisible} gaps divisible by p.")

    paired_prime = 66529
    assert paired_prime in primes_to(paired_prime)
    for k in (4, 5):
        j = 40 // k
        assert all(not witness(k, paired_prime, i) for i in range(1, j))
        solution = witness(k, paired_prime, j)
        assert solution
        print(f"p={paired_prime}, k={k}, first multiplier={j}, denominators={solution}")

    record = 0
    for p in primes_to(250_000):
        if p % 840 != 1:
            continue
        for j in range(1, p//4 + 1):
            solution = witness(4, p, j)
            if solution:
                if j > record:
                    print(f"p={p}, first multiplier={j}, denominators={solution}")
                    record = j
                break


if __name__ == "__main__":
    main()
