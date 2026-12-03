"""Certify sharp common interval endpoints for the 824-weight family after erasures.

Run with Python 3.10+ inside a checkout of the fork. The seed is read from
asieke's immutable-in-this-commit list of indices, not its table of values.
"""
import argparse
import ast
import re
from functools import cache
from itertools import accumulate, combinations
from pathlib import Path

from check_partition_window import partitions_by_parts

ASIEKE = Path(__file__).resolve().parents[2] / "proofs/oeis-a000041.R1.H2.R2.H1.lean"
TEAMWONG = [
    1457, 1453, 1452, 1451, 1450, 1449, 1447, 1445, 1443, 1442, 1437, 1436,
    1433, 1432, 1431, 1430, 1429, 1426, 1425, 1424, 1423, 1422, 1421, 1418,
    1412, 1411, 1410, 1409, 1408, 1407, 1406, 1405, 1399, 1398, 1397, 1393,
    1389, 1388,
]


def upstream_indices():
    source = ASIEKE.read_text()
    lists = []
    for name in ("base", "extra"):
        match = re.search(rf"def {name} : List ℕ := (\[[\d,\s]+\])", source)
        if not match:
            raise ValueError(f"missing upstream list {name}")
        lists.append(ast.literal_eval(match[1]))
    base, extra = lists
    if len(base) + len(extra) != 140:
        raise ValueError("unexpected upstream certificate")
    return base, extra


def family():
    base, extra = upstream_indices()
    indices = base + extra
    indices.extend(TEAMWONG)
    weights = [p + 2 for p in partitions_by_parts(1458)]
    # Preserve every published index, then saturate in increasing index order.
    for k in range(1, len(weights)):
        if all(max(weights[k], weights[j]) % min(weights[k], weights[j]) for j in indices):
            indices.append(k)
    indices.sort()
    values = [weights[k] for k in indices]
    if len(indices) != 824 or any(y % x == 0 for x, y in combinations(values, 2)):
        raise ValueError("invalid antichain")
    return indices, values


def unattainable(target, weights):
    if target < 0:
        return True
    bits = 1
    mask = (1 << (target + 1)) - 1
    for w in weights:
        if w <= target:
            bits |= (bits << w) & mask
    return (bits >> target) & 1 == 0


def central_left(bits, total):
    return ((~bits) & ((1 << (total // 2 + 1)) - 1)).bit_length()


def certify(indices, weights, budget):
    prefix = list(accumulate(weights, initial=0))
    size = len(weights)

    @cache
    def overlap_margin(start, remaining):
        # At stage j an adversary can remove at most the largest 'remaining'
        # weights in [start,j). Subtract their sum using two prefix entries.
        return min(prefix[max(start, j - remaining)] - weights[j] + 1
                   for j in range(start, size))

    left, right = 0, prefix[-1]
    left_witness = right_witness = ()

    def visit(start, lost, bits, total):
        nonlocal left, right, left_witness, right_witness
        remaining = budget - len(lost)
        lo = central_left(bits, total)
        if start == size or 2 * lo + prefix[start] - total <= overlap_margin(start, remaining):
            # Symmetry puts [lo,total-lo] in the retained prefix sums. Future
            # retained weights overlap this interval for every allowed deletion.
            if 2 * lo > total:
                raise ValueError("empty starting interval")
            if lo > left:
                left, left_witness = lo, lost
            worst_extra = min(remaining, size - start)
            hi = prefix[size - worst_extra] - (prefix[start] - total) - lo
            if hi < right:
                right = hi
                right_witness = lost + tuple(indices[size - worst_extra:])
            return
        if remaining:
            visit(start + 1, lost + (indices[start],), bits, total)
        w = weights[start]
        visit(start + 1, lost, bits | (bits << w), total + w)

    visit(0, (), 1, 0)
    if left > right:
        raise ValueError("no common interval")
    for lost, lower in [(left_witness, True), (right_witness, False)]:
        retained = [w for k, w in zip(indices, weights) if k not in lost]
        target = left - 1 if lower else sum(retained) - (right + 1)
        if len(lost) > budget or not unattainable(target, retained):
            raise ValueError("endpoint obstruction failed")
    return left, right, left_witness, right_witness


def reconstruct(indices, weights, omitted, target):
    """Extract within the certified interval for this omission set."""
    kept = [(k, w) for k, w in zip(indices, weights) if k not in omitted]
    prefix = list(accumulate((w for _, w in kept), initial=0))
    required = [prefix[-1] + 1] * (len(kept) + 1)
    for j in reversed(range(len(kept))):
        required[j] = min(required[j + 1], prefix[j] - kept[j][1] + 1)

    tables = [1]
    for start in range(len(kept) + 1):
        lo = central_left(tables[-1], prefix[start])
        if (2 * lo <= min(prefix[start], required[start])
                and lo <= target <= prefix[-1] - lo):
            break
        if start == len(kept):
            raise ValueError("no interval contains this target")
        tables.append(tables[-1] | (tables[-1] << kept[start][1]))
    residual = target
    chosen = []
    for j in reversed(range(len(kept))):
        if j >= start:
            take = residual > prefix[j] - lo
        else:
            take = not (tables[j] >> residual) & 1
        if take:
            k, w = kept[j]
            chosen.append(k)
            residual -= w
    if residual or sum(w for k, w in kept if k in chosen) != target:
        raise ValueError("witness extraction failed")
    return sorted(chosen)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--erasures", type=int, default=5, choices=range(6))
    parser.add_argument("--target", type=int)
    parser.add_argument("--omit", type=int, nargs="*", default=[], metavar="INDEX")
    args = parser.parse_args()
    indices, weights = family()
    omitted = set(args.omit)
    if len(omitted) > args.erasures or not omitted.issubset(indices):
        parser.error("--omit must name at most --erasures distinct family indices")
    if omitted and args.target is None:
        parser.error("--omit requires --target")
    left, right, lo_bad, hi_bad = certify(indices, weights, args.erasures)
    print(f"After at most {args.erasures} erasures: [{left}, {right}]")
    print(f"Erasing indices {lo_bad} prevents {left - 1}.")
    print(f"Erasing indices {hi_bad} prevents {right + 1}.")
    if args.target is not None:
        if not left <= args.target <= right:
            parser.error("--target is outside the certified common interval")
        print("Witness indices:", reconstruct(indices, weights, omitted, args.target))
