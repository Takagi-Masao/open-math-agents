"""Bound the number of extra reserve weights for the frozen local pool at e=1024."""
from bisect import bisect_left, bisect_right
from functools import cache
from heapq import heappop, heappush
from itertools import combinations

from flint import fmpz

from check_partition_window import partitions_by_pentagonal_recurrence
from replay_repaired_gaps import interval_certificate


@cache
def weight(index):
    return int(fmpz(index).partitions_p()) + 2


def count_bound(x, seed, local):
    # Rounding down admits every local subset whose true sum is <= 65X/64.
    scale = 65536
    cap = 65 * scale // 64
    ways = [1] + [0] * cap
    for w in local:
        cost = w * scale // x
        assert 0 < cost <= cap
        for j in range(cap, cost - 1, -1):
            ways[j] += ways[j - cost]
    shifts = {0}
    for w in seed:
        shifts |= {s + w for s in shifts}
    assert len(shifts) == 228
    targets = x // 64 + 1
    choices = len(shifts) * sum(ways)
    assert choices * 2**225 < targets <= choices * 2**226
    return 226


def covering_reserve(x, seed, local, below):
    extra = []

    def compatible(w):
        return (all(w % v and v % w for v in seed + extra)
                and all(v % w for v in local))

    scanned = 50
    for i in range(13, scanned + 1):
        w = weight(i)
        if compatible(w):
            extra.append(w)
    left, right, _ = interval_certificate(seed + extra)
    total = required = 0
    for w in local:
        required = max(required, w - total)
        total += w

    # Try the largest eligible weight that the current interval can absorb.
    # The heap also retains smaller options skipped by previous choices.
    candidates = []
    while right - left + 1 < required:
        end = bisect_right(below, right - left + 1, key=weight) - 1
        for i in range(scanned + 1, end + 1):
            heappush(candidates, -weight(i))
        scanned = end
        while candidates:
            w = -heappop(candidates)
            if compatible(w):
                break
        else:
            raise ValueError("the available smaller weights cannot extend this interval")
        extra.append(w)
        right += w

    all_weights = sorted(seed + extra + local)
    assert all(b % a for a, b in combinations(all_weights, 2))
    for w in local:
        assert w <= right - left + 1
        right += w
    assert left <= x and right >= 2*x
    assert len(extra) == 1022
    return len(extra), left, right


def check():
    x = 2**1024
    lower = -(-x // (17*1024))
    cap = min(512*lower, 2*x)
    indices = range(100001)
    assert weight(indices[-1]) > cap
    first = bisect_left(indices, lower, key=weight)
    end = bisect_right(indices, cap, key=weight)
    assert (first, end) == (77309, 78671)
    seed = [weight(k) for k in range(4, 13)]
    local = []
    for k in range(first, end):
        w = weight(k)
        if all(w % v for v in seed + local):
            local.append(w)
    assert len(local) == 847
    minimum = count_bound(x, seed, local)
    maximum, left, right = covering_reserve(x, seed, local, range(first))
    print(f'{minimum} <= least extra reserve size <= {maximum}')
    print(f'certified interval [{left}, {right}]')

    # Independent Euler recurrence checks every weight in the search domain.
    p = partitions_by_pentagonal_recurrence(end)
    assert all(weight(k) == p[k] + 2 for k in range(4, end + 1))


if __name__ == '__main__':
    check()
