"""Independently replay the e=37 local-pool gap. Requires python-flint."""
from itertools import combinations, count

from flint import fmpz


EXPONENT = 37
X = 2**EXPONENT
WIDTH = 32768
FIRST_RAW = 137438957553
FIRST_CORRECTED = 137438957836
LAST = 137438958492


def local_pool():
    lower = -(-X // (17 * EXPONENT))
    upper = min(512 * lower, 2 * X)
    reserved = []
    local = []
    for index in count(4):
        weight = int(fmpz(index).partitions_p()) + 2
        if weight > upper:
            break
        if index <= 12:
            reserved.append((index, weight))
        elif weight >= lower and all(weight % old for _, old in reserved + local):
            local.append((index, weight))
    assert len(local) == 34
    assert all(a % b and b % a for (_, a), (_, b) in combinations(reserved + local, 2))
    return reserved, local


def ordered_sums(pool):
    # Before sorting, the list index is the bit mask of the subset.
    sums = [0]
    for _, weight in pool:
        sums += [s + weight for s in sums]
    return sorted((s, mask) for mask, s in enumerate(sums))


def strip_witnesses(pool, low, high):
    """Slide two pointers over the second sorted half as the first half increases."""
    evens, odds = pool[::2], pool[1::2]
    right = ordered_sums(odds)
    begin = end = len(right)
    answers = {}
    for a, amask in ordered_sums(evens):
        while begin and a + right[begin - 1][0] >= low:
            begin -= 1
        while end and a + right[end - 1][0] > high:
            end -= 1
        for j in range(begin, end):
            b, bmask = right[j]
            if a + b not in answers:
                answers[a + b] = sorted(index for half, mask in ((evens, amask), (odds, bmask))
                                        for bit, (index, _) in enumerate(half) if mask & (1 << bit))
    return answers


def check_gap(reached, first, last):
    assert first - 1 in reached and last + 1 in reached
    assert all(n not in reached for n in range(first, last + 1))


def replay():
    reserved, local = local_pool()
    shifts = {s for s, _ in ordered_sums(reserved)}
    assert max(shifts) == 283
    high = X + WIDTH - 1
    raw = strip_witnesses(local, X - max(shifts), high)
    corrected = {s + d for s in raw for d in shifts if X <= s + d <= high}
    check_gap(raw, FIRST_RAW, LAST)
    check_gap(corrected, FIRST_CORRECTED, LAST)
    assert WIDTH - sum(n >= X for n in raw) == 32576
    assert WIDTH - len(corrected) == 8688
    weights = dict(reserved + local)
    for target, support in ((FIRST_RAW - 1, raw[FIRST_RAW - 1]),
                            (FIRST_CORRECTED - 1, sorted([k for k, _ in reserved] + raw[FIRST_RAW - 1])),
                            (LAST + 1, raw[LAST + 1])):
        assert sum(weights[k] for k in support) == target
        print(f'{target}: indices {support}')
    print(f'Raw gap [{FIRST_RAW}, {LAST}] ({LAST - FIRST_RAW + 1} integers).')
    print(f'Corrected gap [{FIRST_CORRECTED}, {LAST}] ({LAST - FIRST_CORRECTED + 1} integers).')


if __name__ == '__main__':
    replay()
