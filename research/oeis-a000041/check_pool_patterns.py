"""Verify the numerical hypotheses of the 16-divisor construction with python-flint."""
from itertools import combinations
from math import gcd, prod

from flint import fmpz


ANCHOR = 5514
# The small factors are listed with multiplicity. The remaining cofactor is
# certified prime with FLINT's is_prime (not its probable-prime test).
SMALL_FACTORS = {
    229: (), 894: (), 3134: (67,), 5164: (11,), 6879: (13,), 12199: (29,),
    12304: (), 14509: (83, 367), 17169: (17,), 23574: (23,), 29629: (131,),
    56859: (5413,), 63229: (), 64804: (), 74289: (), 77579: (),
}


def check():
    d = 24 * ANCHOR - 1
    pb = int(fmpz(ANCHOR).partitions_p())
    if d != 5 * 7 * 19 * 199 or ANCHOR % 35 != 19:
        raise ValueError("anchor hypotheses failed")
    pool = {k: int(fmpz(k).partitions_p()) + 2 for k in range(19, max(SMALL_FACTORS) + 1, 35)}
    if any(w % 35 != 2 for w in pool.values()):
        raise ValueError("unexpected Ramanujan residue")
    selected = []
    prime_support = set()
    for k, small in SMALL_FACTORS.items():
        w = pool[k]
        cofactor, remainder = divmod(w, prod(small))
        factors = (*small, cofactor)
        if remainder or prod(factors) != w:
            raise ValueError(f"incorrect factorization at {k}")
        for q in factors:
            if q < 5 or not fmpz(q).is_prime():
                raise ValueError(f"nonprime factor at {k}")
            if pb % q == 0 or pow(-d, (q - 1) // 2, q) != q - 1:
                raise ValueError(f"Choi–Lee criterion failed at {k}")
        if fmpz(w).is_perfect_power() or fmpz(w - 2).is_perfect_power():
            raise ValueError(f"unexpected perfect power at {k}")
        if any(w % u == 0 for j, u in pool.items() if j < k):
            raise ValueError(f"proper pool divisor at {k}")
        selected.append(w)
        prime_support.update(factors)
    if any(gcd(x, y) != 1 for x, y in combinations(selected, 2)):
        raise ValueError("lower weights must be pairwise coprime")
    print(f"Verified {len(selected)} pool-minimal weights, {len(prime_support)} primes, "
          f"and a {prod(selected).bit_length()}-bit product.")


if __name__ == "__main__":
    check()
