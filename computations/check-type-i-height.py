"""Compare the predicted least height with direct ordered divisor pairs for 4/p."""
from collections import Counter
from pathlib import Path
from runpy import run_path


def main():
    helpers = run_path(str(Path(__file__).with_name("check-four-prime-shifts.py")))
    limit = 250_000
    smallest = helpers["prime_table"](limit)
    counts = Counter()
    for p in range(5, limit + 1, 4):
        if smallest[p] != p:
            continue
        x = (p + 3) // 4
        factors = helpers["factor"](x, smallest)
        pairs = helpers["direct_pairs"](p, 3, x, factors)
        heights = [z for y, z in pairs if (y % p == 0) != (z % p == 0)]
        eligible = [q for q in factors if q % 3 == 2]
        assert bool(heights) == bool(eligible)
        if heights:
            index = min(eligible)
            assert 3 * min(heights) == p * x + p * p * index
            counts[index] += 1
        else:
            counts[None] += 1
    print(f"Checked {sum(counts.values())} prime inputs up to {limit}.")
    for index in [2, 5, 11, None]:
        print(f"Least index {index}: {counts[index]} inputs")


if __name__ == "__main__":
    main()
