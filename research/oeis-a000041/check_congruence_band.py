"""Exact interval at e=4096 with upper indices 4 mod 5 and a 5-divisible extension."""
from bisect import bisect_left, bisect_right
from functools import cache

from flint import fmpz, nmod_poly

from check_partition_window import partitions_by_pentagonal_recurrence
from replay_repaired_gaps import interval_certificate


@cache
def weight(n):
    return int(fmpz(n).partitions_p()) + 2


def band(e):
    x = 1 << e
    lower = (64*x + e - 1) // e
    indices = range(e*e)
    assert weight(indices[-1]) >= 2*lower
    first = bisect_left(indices, lower, key=weight)
    end = bisect_left(indices, 2*lower, key=weight)
    return x, range(first), range(first + (4-first) % 5, end, 5)


def reserve(below, upper):
    seed = []
    for k in range(4, 1001):
        w = weight(k)
        if w % 5 and all(w % v for v in seed) and all(v % w for v in upper):
            seed.append(w)
    lo, hi, _ = interval_certificate(seed)

    seen = set()
    extra = []
    for _ in range(len(below)):
        if hi - lo + 1 >= upper[-1]:
            return seed, extra, lo, hi
        last = bisect_right(below, hi - lo + 1, key=weight) - 1
        for k in range(last, 3, -1):
            if k in seen:
                continue
            seen.add(k)
            w = weight(k)
            if w % 5 or any(w % s == 0 or s % w == 0 for s in seed):
                continue
            if all(w % v and (j < k or v % w) for j, v in extra):
                extra.append((k, w))
                hi += w
                break
        else:
            raise ValueError('no compatible weight within the interval length')
    raise ValueError('exhausted the smaller band')


def audit_residues(indices, modulus):
    # Invert Euler's pentagonal series. This uses polynomial arithmetic,
    # independently of the partitions_p implementation.
    last = max(indices)
    den = [0] * (last + 1)
    den[0] = 1
    j = 1
    while (offset := j * (3*j - 1) // 2) <= last:
        sign = -1 if j % 2 else 1
        den[offset] = sign
        if offset + j <= last:
            den[offset + j] = sign
        j += 1
    coeffs = nmod_poly(den, modulus).inverse_series_trunc(last + 1)
    assert all((weight(k) - 2) % modulus == int(coeffs[k]) for k in indices)


def check():
    x, below, upper_indices = band(4096)
    upper = [weight(k) for k in upper_indices]
    threshold = 64*x // 4096
    assert all(threshold <= v < 2*threshold and v % 5 == 2 for v in upper)
    assert below.stop > 1000
    seed, extra, lo, hi = reserve(below, upper)
    assert (len(seed), len(extra), len(upper), lo) == (831, 4054, 120, 69818)
    # Sorting makes one remainder per pair sufficient in this fresh audit.
    values = sorted(seed + [v for _, v in extra] + upper)
    for j, w in enumerate(values):
        assert all(w % values[i] for i in range(j))
    assert all(v % 5 == 0 for _, v in extra)
    for v in upper:
        assert v <= hi - lo + 1
        hi += v
    assert lo <= x and hi >= 2*x and 1000*hi//x == 2742
    # Round down to a rigorous integer lower bound on the endpoint ratio.
    print(f'{len(values)} weights cover [{lo}, U], floor(1000 U/2^4096)={1000*hi//x}.')
    print(f'Largest lower extension index: {max(k for k, _ in extra)}.')

    # The earlier contiguous certificate overlaps at lo. Replay its endpoints
    # with the published verifier separately (commands in the note).
    table = partitions_by_pentagonal_recurrence(1000)
    assert all(weight(k) == table[k] + 2 for k in range(1, 1001))
    audited = [*range(4, 1001), *(k for k, _ in extra), *upper_indices]
    for modulus in (5, 65537):
        audit_residues(audited, modulus)
    print('Euler residues mod 5 and 65537 agree at all selected indices.')


if __name__ == '__main__':
    check()
