"""Check the finite antichain certificate around 10**2026 + 41.

Requires python-flint. Pass --offset N to print a representation of
10**2026 + 41 + N. The certificate is checked before extracting a witness.
"""

import argparse
import json
from math import gcd
from pathlib import Path

from flint import fmpz


CENTER = 10**2026 + 41
SEED_LEFT = 3373
SEED_RIGHT = 594574


def certify_pool(weights, seed, extension, left, right):
    # Bit s is set if some subset of this prefix has sum s.
    tables = [1]
    for k in seed:
        table = tables[-1]
        tables.append(table | (table << weights[k]))
    mask = (1 << (right - left + 1)) - 1
    if (tables[-1] >> left) & mask != mask:
        raise ValueError("seed subset sums have a gap in the stated interval")

    extensions = []
    for k in extension:
        if weights[k] > right - left + 1:
            raise ValueError(f"intervals fail to meet at index {k}")
        extensions.append((k, right))
        right += weights[k]
    return right, tables, extensions


def run(offset, print_indices):
    certificate = json.loads(Path(__file__).with_name("interval-2026.json").read_text())
    top = certificate["top_indices"]
    fixed = top + certificate["middle_indices"]
    seed = certificate["lower_seed_indices"]
    extension = certificate["extension_indices"]
    indices = fixed + seed + extension
    if min(indices) < 1 or len(set(indices)) != len(indices):
        raise ValueError("certificate requires distinct positive indices")

    weights = {}
    for k in indices:
        value = fmpz(k).partitions_p()
        if value.is_perfect_power():
            raise ValueError(f"underlying p({k}) is a perfect power")
        weights[k] = int(value) + 2

    ordered = sorted(weights.values())
    for i, smaller in enumerate(ordered):
        if any(larger % smaller == 0 for larger in ordered[i + 1:]):
            raise ValueError(f"dividing pair with smaller weight {smaller}")

    top_total = sum(weights[k] for k in top)
    if top_total > CENTER or (len(top) + 1) * min(weights[k] for k in top) <= top_total:
        raise ValueError("largest summands fail the stated size bound")

    right, tables, extensions = certify_pool(weights, seed, extension, SEED_LEFT, SEED_RIGHT)

    # The large-target argument uses the pool after removing w(9) = 32.
    congruence_seed = [k for k in seed if k != 9]
    for k in congruence_seed + extension:
        remaining = weights[k]
        while (factor := gcd(remaining, 6)) > 1:
            remaining //= factor
        if remaining == 1:
            raise ValueError(f"weight at index {k} has no prime factor above 3")
    congruence_right, _, _ = certify_pool(weights, congruence_seed, extension, 4630, 593285)
    if congruence_right != 36810569610930281432477:
        raise ValueError("unexpected endpoint for the congruence argument")

    fixed_total = sum(weights[k] for k in fixed)
    left_offset = fixed_total + SEED_LEFT - CENTER
    right_offset = fixed_total + right - CENTER
    print(f"All offsets [{left_offset}, {right_offset}] have an exact representation.")
    print(f"Interval size: {right_offset - left_offset + 1}.")
    if not left_offset <= offset <= right_offset:
        raise ValueError("offset is outside the certified interval")

    goal = CENTER + offset - fixed_total
    chosen = fixed.copy()
    for k, prior_right in reversed(extensions):
        if goal > prior_right:
            chosen.append(k)
            goal -= weights[k]
    for i in range(len(seed) - 1, -1, -1):
        if not (tables[i] >> goal) & 1:
            chosen.append(seed[i])
            goal -= weights[seed[i]]
    if goal != 0 or sum(weights[k] for k in chosen) != CENTER + offset:
        raise ValueError("reconstructed sum does not match target")
    print(f"Verified {len(chosen)} summands at offset {offset}.")
    if print_indices:
        print(json.dumps(sorted(chosen)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offset", type=int, default=None)
    args = parser.parse_args()
    run(0 if args.offset is None else args.offset, args.offset is not None)
