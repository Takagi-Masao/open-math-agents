"""Reproduce the finite checks from the A000041 attempt.

Run with Python 3 for the prime-divisor certificate. The optional
--check-primitive-windows and --check-powers searches use python-flint.
"""

import argparse
from functools import cache
from math import isqrt


START = 10_561
PRIMES = (
    7, 11, 13, 17, 19, 29, 31, 43, 61, 97, 109, 127, 139, 173, 179,
    227, 239, 307, 419, 773, 1031, 1123, 1549, 3803, 13499, 20549,
    23017, 35393, 315779, 6989369, 8012317,
)


def partitions_by_parts(limit):
    counts = [1] + [0] * limit
    for part in range(1, limit + 1):
        # Before this pass all partitions use parts strictly below 'part'.
        # Removing one copy of 'part' accounts for the additional partitions.
        for total in range(part, limit + 1):
            counts[total] += counts[total - part]
    return counts


def partitions_by_pentagonal_recurrence(limit):
    offsets = []
    j = 1
    while j * (3 * j - 1) // 2 <= limit:
        sign = 1 if j % 2 else -1
        offsets.append((j * (3 * j - 1) // 2, sign))
        offsets.append((j * (3 * j + 1) // 2, sign))
        j += 1

    counts = [1]
    for n in range(1, limit + 1):
        value = 0
        for offset, sign in offsets:
            if offset > n:
                break
            value += sign * counts[n - offset]
        counts.append(value)
    return counts


def check_window():
    end = START + isqrt(START) // 2
    counts = partitions_by_parts(end)
    if counts != partitions_by_pentagonal_recurrence(end):
        raise ValueError("partition tables disagree")
    if len(set(PRIMES)) != len(PRIMES):
        raise ValueError("duplicate modulus")
    for q in PRIMES:
        if q < 7 or any(q % d == 0 for d in range(2, isqrt(q) + 1)):
            raise ValueError(f"invalid prime modulus {q}")
    for n in range(START + 1, end + 1):
        weight = counts[n] + 2
        if not any(q < weight and weight % q == 0 for q in PRIMES):
            raise ValueError(f"uncovered index {n}")
    print(f"All {end - START} weights p(k)+2 for {START} < k <= {end} "
          f"have a proper divisor among the {len(PRIMES)} listed primes.")


def check_powers():
    from flint import fmpz

    first, last = 100_100_001, 100_110_000
    for n in range(first, last + 1):
        if fmpz(n).partitions_p().is_perfect_power():
            raise ValueError(f"perfect power found at n={n}")
    print(f"No perfect power among the {last - first + 1} partition numbers "
          f"for {first} <= n <= {last}.")


def check_primitive_windows():
    from flint import fmpz

    first, last = 8191, 119827
    limit = last + isqrt(last) // 2
    weights = [int(fmpz(k).partitions_p()) + 2 for k in range(limit + 1)]
    if any(a >= b for a, b in zip(weights[1:], weights[2:])):
        raise ValueError("weights for positive indices must increase")

    # Inside this finite prefix every nonminimal weight has a minimal divisor.
    small = [v for k, v in enumerate(weights[1:151], start=1)
             if all(v % u for u in weights[1:k])]

    @cache
    def primitive(k):
        v = weights[k]
        return (all(v % u for u in small) and
                all(v % weights[j] for j in range(151, k)))

    tight = 10614
    survivors = [k for k in range(tight + 1, tight + isqrt(tight) // 2 + 1)
                 if primitive(k)]
    if survivors != [10632, 10636, 10638, 10645, 10659]:
        raise ValueError(f"unexpected witnesses at {tight}: {survivors}")

    start = first
    batches = 0
    while start <= last:
        end = start + isqrt(start) // 2
        witnesses = []
        for k in range(end, start, -1):
            if primitive(k):
                witnesses.append(k)
                if len(witnesses) == 5:
                    break
        if len(witnesses) < 5:
            raise ValueError(f"shortage of witnesses at {start}")
        # These five remain inside every window until its start reaches
        # the smallest witness. The right endpoint is nondecreasing.
        start = min(witnesses)
        batches += 1
    print(f"Minimum primitive weights per window over {first}..{last}: "
          f"5 (attained at {tight}); checked {batches} batches.")

    # Build the seed required by the project's reduction at index 8191.
    selected = list(weights[4:13])
    if selected != [7, 9, 13, 17, 24, 32, 44, 58, 79]:
        raise ValueError("unexpected starting weights")
    if any(v % u == 0 for i, v in enumerate(selected) for u in selected[:i]):
        raise ValueError("seed contains a dividing pair")
    total = sum(selected)
    for k in range(13, first + 1):
        v = weights[k]
        if v + 119 <= total and all(v % u for u in selected):
            selected.append(v)
            total += v
    if selected[-1] != weights[first]:
        raise ValueError("seed did not reach the first certified window")

    # This maximal-step path bounds every possible path from above.
    k = first
    depth = 0
    while k <= last:
        k += isqrt(k) // 2
        depth += 1
    print(f"Seed has {len(selected)} weights ending at index {first}. "
          f"Every choice history can branch five ways for {depth} levels.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-powers", action="store_true")
    parser.add_argument("--check-primitive-windows", action="store_true")
    args = parser.parse_args()
    check_window()
    if args.check_powers:
        check_powers()
    if args.check_primitive_windows:
        check_primitive_windows()
