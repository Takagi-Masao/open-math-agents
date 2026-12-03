"""Replay the two greedy selection rules registered in desk note 1112881.

The calculations use Python's exact integers. High strips enumerate half-sums
only where their totals can contribute to the target or its correction.
Use --blockers to print the first dividing index for every rejected candidate.
Use --repair to test the extra weights registered in desk note 1116773.
"""
import argparse
from bisect import bisect_left, bisect_right
from itertools import combinations

from check_partition_window import partitions_by_pentagonal_recurrence


def select(weights, low, high):
    seed = list(range(4, 13))
    kept, blocked = [], []
    for k in range(13, len(weights)):
        w = weights[k]
        if w > high:
            break
        if w < low:
            continue
        blocker = next((i for i in seed + kept if w % weights[i] == 0), None)
        if blocker is None:
            kept.append(k)
        else:
            blocked.append((k, blocker))
    assert all(weights[j] % weights[i] for i, j in combinations(seed + kept, 2))
    return kept, blocked


def subset_bits(values, upper):
    bits = 1
    mask = (1 << (upper + 1)) - 1
    for w in values:
        if w <= upper:
            bits |= (bits << w) & mask
    return bits


def half_sums(values, upper):
    sums = [0]
    for w in values:
        sums.extend([s + w for s in sums if s + w <= upper])
    return sorted(sums)


def strip_bits(values, low, high):
    """Bit j records whether low+j is attainable, including both endpoints."""
    mid = len(values) // 2
    left = half_sums(values[:mid], high)
    right = half_sums(values[mid:], high)
    buf = bytearray((high - low + 8) // 8)
    for a in left:
        start = bisect_left(right, low - a)
        end = bisect_right(right, high - a)
        for b in right[start:end]:
            offset = a + b - low
            buf[offset // 8] |= 1 << (offset % 8)
    return int.from_bytes(buf, 'little')


def gap_stats(bits, start, length):
    """Count missed integers and locate the first longest run of them."""
    mask = (1 << length) - 1
    missing = ~bits & mask
    count = missing.bit_count()
    if not count:
        return 0, 0, None
    # Intersect shifted masks: bit i is set iff a run starts at i.
    runs = [missing]
    span = 1
    while (doubled := runs[-1] & (runs[-1] >> span)):
        runs.append(doubled)
        span *= 2
    starts = runs.pop()
    best = span
    for mask in reversed(runs):
        span //= 2
        extended = starts & (mask >> best)
        if extended:
            starts = extended
            best += span
    first = (starts & -starts).bit_length() - 1
    return count, best, start + first


def global_interval(weights, indices):
    # This prefix has small enough total for an exact bitset. Covering a
    # central interval then reduces every later check to one integer comparison.
    prefix = [weights[k] for k in indices if k <= 54]
    subtotal = sum(prefix)
    bits = subset_bits(prefix, subtotal)
    left = (~bits & ((1 << (subtotal // 2 + 1)) - 1)).bit_length()
    right = subtotal - left
    assert (left, right) == (389634, 1367650)
    for k in indices:
        if k > 54:
            w = weights[k]
            if w > right - left + 1:
                raise ValueError(f'interval extension failed at index {k}')
            right += w
    return left, right


def record(label, e, indices, rejected, before, after, blockers):
    print(label, e, len(indices), len(rejected), *before, *after, sep='	')
    if blockers:
        print('  rejected k:divisor-index', ' '.join(f'{k}:{j}' for k,j in rejected))


def check(blockers):
    weights = [p + 2 for p in partitions_by_pentagonal_recurrence(450)]
    seed = weights[4:13]
    correction = sum(seed)
    assert correction == 283
    global_ids, _ = select(weights, 0, weights[-1])
    lo, hi = global_interval(weights, global_ids)
    print(f'Global tail through k=450: {len(global_ids)} entries, [{lo}, {hi}].')
    print('rule e kept blocked missing_before longest_before start_before missing_after longest_after start_after')
    for e in [*range(17, 27), 33, 35, 37]:
        x = 1 << e
        high = 2*x if e <= 26 else x + 32767
        length = high - x + 1
        u = (x + 17*e - 1) // (17*e)
        for label, lower, upper in [('global', 0, 2*x), ('local', u, min(512*u, 2*x))]:
            ids, rejected = select(weights, lower, upper)
            if label == 'global' and lo <= x and high <= hi:
                record(label, e, ids, rejected, (0,0,None), (0,0,None), blockers)
                continue
            vals = [weights[k] for k in ids]
            start = x - correction
            if e <= 26:
                bits = subset_bits(vals, high) >> start
            else:
                bits = strip_bits(vals, start, high)
            before = gap_stats(bits >> correction, x, length)
            for w in seed:
                bits |= bits << w
            after = gap_stats(bits >> correction, x, length)
            record(label, e, ids, rejected, before, after, blockers)


ORIGINAL_STRIPS = (33, 35, 37)
FRESH_STRIPS = (27, 29, 31, 34, 36, 38, 39, 40, 41)


def repair_indices(weights, local, lower):
    fixed = list(range(4, 13)) + local
    added = []
    for k in range(13, len(weights)):
        w = weights[k]
        if w >= lower:
            break
        if all(w % weights[i] and weights[i] % w for i in fixed + added):
            added.append(k)
            if len(added) == 6:
                break
    values = sorted(weights[k] for k in fixed + added)
    assert all(b % a for a, b in combinations(values, 2))
    return added


def repair_measurement(weights, e):
    x = 1 << e
    high = 2*x if e <= 26 else x + 32767
    length = high - x + 1
    lower = (x + 17*e - 1) // (17*e)
    upper = min(512*lower, 2*x)
    assert weights[-1] > upper
    local, _ = select(weights, lower, upper)
    added = repair_indices(weights, local, lower)
    seed = weights[4:13]
    shifts = [weights[k] for k in added]
    start = x - sum(seed) - sum(shifts)
    assert start >= 0
    base = [weights[k] for k in local]
    bits = subset_bits(base, high) >> start if e <= 26 else strip_bits(base, start, high)
    for w in seed:
        bits |= bits << w
    stats = [gap_stats(bits >> (x - start), x, length)]
    for w in shifts:
        bits |= bits << w
        stats.append(gap_stats(bits >> (x - start), x, length))
    return added, stats


def check_repair():
    weights = [p + 2 for p in partitions_by_pentagonal_recurrence(450)]
    print('sample e added_indices missed_by_prefix longest_after first_longest_after')
    for sample, exponents in [('original', (*range(17, 27), *ORIGINAL_STRIPS)),
                              ('fresh', FRESH_STRIPS)]:
        for e in exponents:
            added, stats = repair_measurement(weights, e)
            print(sample, e, ','.join(map(str, added)), ','.join(str(s[0]) for s in stats),
                  stats[-1][1], stats[-1][2], sep='	')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--blockers', action='store_true')
    mode.add_argument('--repair', action='store_true')
    args = parser.parse_args()
    if args.repair:
        check_repair()
    else:
        check(args.blockers)
