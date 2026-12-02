"""Verify the Choi–Lee witness in modular-antichain.md with python-flint and SymPy."""

from math import gcd, isqrt, prod

from flint import fmpz
from sympy import partition


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def main():
    b = 446_289_691
    d = 24 * b - 1
    primes = [q for q in range(5, 102) if is_prime(q)]
    if d != 113 * 94_787_191 or not all(is_prime(q) for q in (113, 94_787_191)):
        raise ValueError("invalid squarefree factorization")

    modulus = prod(primes)
    for q in primes:
        if pow(-d, (q - 1) // 2, q) != q - 1:
            raise ValueError(f"failed quadratic nonresidue test at {q}")
    value = int(fmpz(b).partitions_p())
    if value != int(partition(b)):
        raise ValueError("partition implementations disagree")
    if gcd(value, modulus) != 1 or value % modulus != 6511732827213424785968370128328490259:
        raise ValueError("failed the coefficient test")
    print(f"All {len(primes)} prime tests passed. The two implementations agree "
          f"on the {value.bit_length()}-bit partition number.")


if __name__ == "__main__":
    main()
