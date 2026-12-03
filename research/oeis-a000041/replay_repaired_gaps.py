"""Replay the six-weight failures using FLINT and a depth-first subset search."""
from bisect import bisect_left
from itertools import combinations, count

from flint import fmpz


def families(exponent):
    x = 1 << exponent
    u = -(-x // (17 * exponent))
    cap = min(512 * u, 2 * x)
    small, local, seed = [], [], []
    for k in count(4):
        w = int(fmpz(k).partitions_p()) + 2
        if w > cap:
            break
        if k <= 12:
            seed.append(w)
        elif w < u:
            small.append(w)
        elif all(w % v for v in seed + local):
            local.append(w)
    added = []
    for w in small:
        if all(w % v and v % w for v in seed + local + added):
            added.append(w)
    assert all(b % a for a, b in combinations(sorted(seed + local + added), 2))
    return seed, local, added


def search_band(pool, low, high):
    # Store sums of the 21 smallest weights. Traverse the other choices in
    # decreasing order, pruning by the total of all remaining weights.
    cut = min(21, len(pool))
    left = [0]
    for w in pool[:cut]:
        left += [v + w for v in left]
    left.sort()
    right = pool[cut:]
    available = [left[-1]]
    for w in right:
        available.append(available[-1] + w)
    found = set()

    def visit(n, subtotal):
        if subtotal > high or subtotal + available[n] < low:
            return
        if n:
            visit(n - 1, subtotal)
            visit(n - 1, subtotal + right[n - 1])
            return
        j = bisect_left(left, low - subtotal)
        while j < len(left) and left[j] + subtotal <= high:
            found.add(left[j] + subtotal)
            j += 1

    visit(len(right), 0)
    return found


def interval_certificate(pool):
    # Try successive small exact prefixes. Once a central interval exists,
    # check every remaining weight before accepting that prefix as a seed.
    pool = sorted(pool)
    bits, total = 1, 0
    for size, weight in enumerate(pool, 1):
        if total + weight > 4_000_000:
            raise ValueError('no seed within bitset budget')
        total += weight
        bits |= bits << weight
        left = ((~bits) & ((1 << (total // 2 + 1)) - 1)).bit_length()
        right = total - left
        if left > right:
            continue
        for w in pool[size:]:
            if w > right - left + 1:
                break
            right += w
        else:
            return left, right, size
    raise ValueError('no interval certificate')


def check_bridge(e, additions, expected_requirement, expected_interval):
    seed, local, lower = families(e)
    subtotal = required = 0
    for weight in local:
        required = max(required, weight - subtotal)
        subtotal += weight
    assert required == expected_requirement
    left, right, _ = interval_certificate(seed + lower[:additions])
    assert (left, right) == expected_interval
    assert right - left + 1 >= required
    assert left <= 2**e and right + subtotal >= 2**(e + 1)
    print(f'e={e}: {additions} smaller additions, seed block [{left}, {right}], '
          f'required length {required}, final right endpoint {right + subtotal}.')


def replay(e, expected_count, first, length):
    seed, local, added = families(e)
    x, width = 1 << e, 32768
    shifts = {0}
    for w in seed + added[:6]:
        shifts |= {s + w for s in shifts}
    high = x + width - 1
    raw = search_band(local, x - max(shifts), high)
    covered = {s + d for s in raw for d in shifts if x <= s + d <= high}
    misses = sorted(set(range(x, high + 1)) - covered)
    assert len(misses) == expected_count
    runs = []
    for n in misses:
        if not runs or n != runs[-1][1] + 1:
            runs.append([n, n])
        else:
            runs[-1][1] = n
    a, b = max(runs, key=lambda run: run[1] - run[0])
    assert (a, b) == (first, first + length - 1)
    assert a - 1 in covered and b + 1 in covered
    lo, hi, size = interval_certificate(seed + local + added)
    assert lo <= x and hi >= 2 * x
    print(f'e={e}: {len(misses)} missing, gap [{a}, {b}], both neighbors covered.')
    print(f'All {len(added)} smaller additions: [{lo}, {hi}], exact prefix size {size}.')


if __name__ == '__main__':
    replay(55, 1994, 36028797018991624, 1004)
    replay(56, 23458, 72057594037936249, 12595)
    check_bridge(37, 43, 384276338, (552, 437996493))
    check_bridge(55, 106, 40718063627364, (540, 41504687897107))
    check_bridge(56, 113, 92100829728042, (540, 95089325495157))
