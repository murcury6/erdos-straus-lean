"""Certify the B_5 prime attaining the 4/3 minimum-count endpoint."""

from math import gcd, isqrt, prod


def primes_through(limit):
    return [
        n for n in range(2, limit + 1)
        if all(n % d for d in range(2, isqrt(n) + 1))
    ]


def certify_prime(n, known_part, small_primes):
    # Pocklington's theorem only needs a completely factored part > sqrt(n).
    if (n - 1) % known_part or known_part * known_part <= n:
        raise ValueError("Factored part is insufficient")
    residual = known_part
    factors = []
    for r in small_primes:
        if residual % r == 0:
            factors.append(r)
            while residual % r == 0:
                residual //= r
    if residual != 1:
        raise ValueError("Factored part has an unknown prime divisor")

    for base in range(2, 100):
        if pow(base, n - 1, n) != 1:
            raise ValueError("Fermat witness for compositeness")
        factors = [
            r for r in factors
            if gcd(pow(base, (n - 1) // r, n) - 1, n) != 1
        ]
        if not factors:
            return
    raise ValueError(f"Missing Pocklington witnesses for {factors}")


def main():
    small_primes = primes_through(997)
    modulus = 18_918_900 * prod(small_primes)
    assert modulus % 8 == 0 and (modulus // 8) % 2 == 1
    k = 7022
    q = 1 + (4 * k + 2) * (modulus // 8)
    p = 5 * q * q - 4
    certify_prime(q, q - 1, small_primes)
    certify_prime(p, 5 * (q - 1) // 2, small_primes)
    assert q % 4 == 3 and p % modulus == 1
    assert (p + 4) // 5 == q * q
    print(f"Certified q ({len(str(q))} digits) and p ({len(str(p))} digits).")
    print("p = 1 mod B_5, T = q^2, F = 3, R = 1, B = 4/3.")


if __name__ == "__main__":
    main()
