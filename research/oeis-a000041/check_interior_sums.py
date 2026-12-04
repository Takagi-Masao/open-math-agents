"""Certify full dyadic intervals through the interior sums of twenty local weights."""
from bisect import bisect_left

from replay_repaired_gaps import families, interval_certificate


def check(exponent, additions, expected_gap):
    seed, local, smaller = families(exponent)
    sums = [0]
    for weight in local[:20]:
        sums += [s + weight for s in sums]
    sums.sort()
    assert len(sums) == 2**20
    first = bisect_left(sums, sums[-1] // 4)
    last = len(sums) - 1 - first
    gap = max(sums[j + 1] - sums[j] for j in range(first, last))
    assert gap == expected_gap

    left, right, _ = interval_certificate(seed + smaller[:additions])
    assert right - left + 1 >= gap
    left += sums[first]
    right += sums[last]
    for weight in local[20:]:
        assert weight <= right - left + 1
        right += weight
    assert left <= 2**exponent and right >= 2**(exponent + 1)
    print(f'e={exponent} additions={additions} gap={gap} interval=[{left},{right}]')


if __name__ == '__main__':
    check(37, 21, 1192619)
    check(55, 67, 54039182285)
    check(56, 74, 188320796752)
    check(75, 157, 26072532406862398)
