"""Reproduce the finite inputs for fixed-quotients.md (Python 3.10+)."""
from itertools import combinations
from math import gcd, lcm

from check_erasures import certify, family, reconstruct
from check_partition_window import partitions_by_pentagonal_recurrence


def check_protected_interval():
    indices, weights = family()
    kept_indices, kept_weights, removed = [], [], []
    modulus = 1
    for k, weight in zip(indices, weights):
        unit = weight
        while (factor := gcd(unit, 6)) > 1:
            unit //= factor
        if unit == 1:
            removed.append(weight)
        else:
            kept_indices.append(k)
            kept_weights.append(weight)
            modulus = lcm(modulus, unit)
    if removed != [9, 24, 32] or gcd(modulus, 6) != 1:
        raise ValueError("unexpected unprotected weights or modulus")
    if any(gcd(w, modulus) == 1 for w in kept_weights):
        raise ValueError("a retained weight has no protecting factor")
    print(f"{len(kept_weights)} retained weights. Modulus bit length: {modulus.bit_length()}.")
    for budget in range(6):
        left, right, low_loss, high_loss = certify(kept_indices, kept_weights, budget)
        for t, loss in ((left, low_loss), (right, high_loss)):
            chosen = reconstruct(kept_indices, kept_weights, set(loss), t)
            if set(chosen).intersection(loss):
                raise ValueError("reconstructed witness uses an omitted weight")
        print(f"{budget} further erasures: [{left}, {right}]")


def check_small_quotients():
    # Recompute the partition function by Euler's recurrence. Looking up q*w
    # enumerates pairs with both endpoints in the prefix exactly once.
    values = partitions_by_pentagonal_recurrence(100_000)
    indices = {w + 2: k for k, w in enumerate(values) if k > 0}
    if len(indices) != 100_000:
        raise ValueError("partition weights must be distinct at positive indices")
    pairs = [(i, j, q) for w, i in indices.items() for q in range(2, 101)
             if (j := indices.get(q * w)) is not None]
    expected = [(1, 5, 3), (1, 8, 8), (2, 8, 6), (2, 9, 8), (2, 10, 11),
                (5, 18, 43), (6, 17, 23), (7, 20, 37), (22, 27, 3)]
    if pairs != expected:
        raise ValueError(f"unexpected dividing pairs: {pairs}")
    # All exceptional indices are small enough to check again by direct pairs.
    direct = [(i, j, (values[j] + 2) // (values[i] + 2))
              for i, j in combinations(range(1, 28), 2)
              if (values[j] + 2) % (values[i] + 2) == 0
              and values[j] + 2 <= 100 * (values[i] + 2)]
    if direct != expected:
        raise ValueError("direct pair check disagrees")
    print("2 <= q <= 100, 1 <= i < j <= 100000:", pairs)


if __name__ == "__main__":
    check_protected_interval()
    check_small_quotients()
