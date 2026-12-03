"""Replay desk note 1066091 and check its union with compatible protected weights."""
from bisect import bisect_right
from itertools import combinations
from math import gcd

from flint import fmpz

from check_erasures import certify, family, upstream_indices
from check_partition_window import partitions_by_pentagonal_recurrence


REPORTED = int(
    "6914454644699260576157643518148126395410915075812222587462553925786308547997099988229857"
    "5405392810496969033128131006299539215910259960054442845692461536401768711747385567604317"
    "5183285740111101918773902245651066853689871302087689544185613888153303481738500474015571"
    "20843648362049377344773223455400058854141982279946765527335418180903025514327798886"
)


def check_small_targets(weights):
    sums = set()

    def visit(start, chosen, total):
        sums.add(total)
        for pos in range(start, len(weights)):
            value = weights[pos]
            if total + value >= 60:
                break
            if all(value % other for other in chosen):
                visit(pos + 1, chosen + [value], total + value)

    visit(0, [], 0)
    if sums != {0, *range(3, 60)} - {6}:
        raise ValueError("small-target check failed")


def replay(weights):
    base, extra = upstream_indices()
    bits = 1
    for k in base:
        bits |= bits << weights[k]
    chosen = [weights[k] for k in base]
    total = sum(chosen)
    if total != 283 or any(((bits >> n) & 1) == 0 for n in range(60, 224)):
        raise ValueError("base interval failed")
    for k in extra:
        w = weights[k]
        if w > total - 119:
            raise ValueError("upstream interval does not extend")
        chosen.append(w)
        total += w

    last = max(base + extra)
    additions = []
    while last < len(weights) - 1:
        largest = bisect_right(weights, total - 119) - 1
        for k in range(largest, last, -1):
            w = weights[k]
            if all(w % v for v in chosen) and not fmpz(w - 2).is_perfect_power():
                break
        else:
            raise ValueError("no admissible next index")
        additions.append(k)
        chosen.append(w)
        total += w
        last = k
    if len(additions) != 1031 or total - 60 != REPORTED:
        raise ValueError("replay disagrees with note 1066091")
    return base + extra, additions


def protected(w):
    while (factor := gcd(w, 6)) > 1:
        w //= factor
    return w > 1


def check():
    weights = [p + 2 for p in partitions_by_pentagonal_recurrence(100_000)]
    check_small_targets(weights[1:12])
    upstream, additions = replay(weights)
    small, values = family()
    large = [weights[k] for k in additions]
    eligible = [(k, v) for k, v in zip(small, values) if protected(v)]
    blocked = [k for k, v in eligible if any(w % v == 0 for w in large)]
    if blocked != [15, 21, 23]:
        raise ValueError("unexpected conflicts between the two families")
    kept, lower_weights = zip(*[(k, v) for k, v in eligible if k not in blocked])
    used = set(upstream + additions).union(kept, range(1, 12))
    for k in used:
        p = fmpz(k).partitions_p()
        if p + 2 != weights[k] or (p > 1 and p.is_perfect_power()):
            raise ValueError(f"partition value or nonpower check failed at {k}")
    for indices in (upstream + additions, list(kept) + additions):
        ordered = sorted(weights[k] for k in indices)
        if any(b % a == 0 for a, b in combinations(ordered, 2)):
            raise ValueError("invalid antichain")
    if not all(map(protected, large)):
        raise ValueError("extension contains an unprotected weight")
    lo, hi, _, _ = certify(kept, lower_weights, 0)
    for w in large:
        if w > hi - lo + 1:
            raise ValueError("protected interval has a gap")
        hi += w
    if lo != 166086 or hi - REPORTED != 5575715492658612060672348269468584981391:
        raise ValueError("unexpected joined interval")
    if not 3**726 <= hi - lo + 1 < 3**727:
        raise ValueError("unexpected ternary modulus bound")
    print(f"Replayed {len(upstream)} + {len(additions)} weights to U = {REPORTED}.")
    print(f"Protected family of {len(kept) + len(large)} weights covers [{lo}, {hi}].")
    print(f"Shared-range conflicts at indices {blocked}. Width covers 3^726 residues.")


if __name__ == "__main__":
    check()
