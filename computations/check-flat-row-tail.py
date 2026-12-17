"""Check exact tails, actual Egyptian-fraction counts and the saddle-point asymptotic."""

from fractions import Fraction
from heapq import heapify, heappop, heappush
from math import ceil, exp, expm1, isqrt, log, pi, sqrt
from pathlib import Path
from runpy import run_path

U, V = log(7), log(13)
RATE = U + V + 2*sqrt(U*V)
LEADING = (6/7)*(12/13)*exp((U+V)/2-sqrt(U*V))*sqrt(pi)/(U*V)**0.75


def cutoff(n, i):
    return (4*n*(n+1) + 2*i) // (2*(2*i+1))


def exact_tail(n):
    last = 2*n*(n+1)
    strips = sum(Fraction(6, 7**(n+i+1)*13**(n+cutoff(n, i))) for i in range(last))
    return strips + Fraction(1, 7**(n+last)*13**n)


def least_slow_prime(n):
    """Merge all feasible divisibility progressions at gap 3 and N=1."""
    if n not in (1, 2):
        raise ValueError("This trial-division check covers thresholds n=1 and n=2")
    # Each feasible exponent pair dominates a corner. All corner divisors
    # are 1 modulo 3, so x=2 modulo 3 forces its multiplier to be 2 modulo 3.
    corners = {7**(n+i)*13**(n+cutoff(n, i)) for i in range(2*n*(n+1)+1)}
    frontier = [(2*d, d) for d in corners]
    heapify(frontier)
    while frontier:
        x, d = heappop(frontier)
        p = 364*x-3
        if all(p % factor for factor in range(3, isqrt(p)+1, 2)):
            return p
        heappush(frontier, (x+3*d, d))


def scaled_tail(n):
    """Return F(n)/(leading*sqrt(n)*exp(-rate*n)), with a truncation-error bound."""
    T = n*(n+1)
    center = sqrt(V*T/U)
    half_width = ceil(15*sqrt(center/U) + 40)
    left = max(0, int(center)-half_width)
    right = int(center)+half_width
    def kernel(i):
        k = i+0.5
        return exp(-U*(k-center)**2/k)
    total = 0.0
    for i in range(left, right+1):
        # Exact rational rounding avoids an inaccurate phase for large n.
        residue = (2*i+1)*(2*cutoff(n, i)+1) - 4*T
        overshoot = residue/(2*(2*i+1))
        total += kernel(i)*exp(-V*overshoot)
    gap = 1/(sqrt(1+1/n)+1)  # sqrt(n(n+1))-n without cancellation
    scale = (6/7)*exp((U+V)/2-2*sqrt(U*V)*gap)/(LEADING*sqrt(n))
    # Convexity bounds both omitted tails by geometric series.
    right_slope = U - V*T/(right+0.5)**2
    omitted = kernel(right)/expm1(right_slope)
    if left:
        left_slope = V*T/(left+0.5)**2 - U
        omitted += kernel(left)/expm1(left_slope)
    return scale*total, scale*omitted


def main():
    for n in range(1, 31):
        for i in range(2*n*(n+1)+2):
            j = cutoff(n, i)
            for v in {max(0, j-1), j, j+1}:
                ratio = (1+Fraction(2, 2*(n+i)+1))*(1+Fraction(2, 2*(n+v)+1))
                assert (ratio <= 1+Fraction(1,n)) == (v >= j)
                assert (ratio <= 1+Fraction(1,n)) == ((2*i+1)*(2*v+1) >= 4*n*(n+1))
    for n in range(1, 8):
        original = exact_tail(n)
        reconstructed = scaled_tail(n)[0]*LEADING*sqrt(n)*exp(-RATE*n)
        assert abs(reconstructed/float(original)-1) < 1e-12
    print(f"rate={RATE:.12f}; leading constant={LEADING:.12f}")
    for n in (1, 2, 5, 20, 100, 1000, 10000, 100000, 1000000):
        ratio, err = scaled_tail(n)
        logmass = log(ratio*LEADING*sqrt(n))-RATE*n
        print(f"n={n:<8} log10(F)={logmass/log(10):.7f}  actual/asymptotic={ratio:.8f}  truncation<={err:.3g}")

    count = run_path(str(Path(__file__).with_name("check-paired-discrepancies.py")))["counts"]
    for n, expected in [(1, 60_285_677), (2, 274_574_143_841)]:
        p = least_slow_prime(n)
        assert p == expected
        top, lower = (count(k, p, 3)[1] for k in (364, 4))
        assert 0 < top and n*lower <= (n+1)*top
        print(f"least prime at n={n}: p={p}, Type II counts {top} and {lower}, "
              f"ratio={Fraction(lower, top)}")
    for a,b in [(2, 2), (1, 2), (3, 1)]:
        for m in range(1, 500):
            x=7**a*13**b*m
            if m%7 == 0 or m%13 == 0 or x%3 != 2:
                continue
            p=364*x-3
            if all(p%d for d in range(2, isqrt(p)+1)):
                pairs=[count(k,p,3) for k in (364,4)]
                d0,d1=[2*ii-i for i,ii in pairs]
                assert Fraction(d1,d0) == (1+Fraction(2,2*a+1))*(1+Fraction(2,2*b+1))
                print(f"p={p}, top x={x}, exponents {(a,b)}, counts={pairs}, jump={Fraction(d1,d0)}")
                break
        else:
            raise ValueError("No prime found for the requested test profile")


if __name__ == "__main__":
    main()
