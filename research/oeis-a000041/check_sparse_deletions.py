"""Check the unit differences and the model expansion in sparse-deletions.md."""
from itertools import combinations

import sympy as sp
from flint import fmpz


def check_euler_blocks(limit):
    offsets = [(0, 1)]
    for k in range(1, limit + 1):
        sign = (-1) ** k
        top = k * (3 * k + 1) // 2
        offsets.append((top - k, sign))
        terms = [(top - g, s) for g, s in offsets]
        if min(n for n, _ in terms) != k or sum(s for _, s in terms) != 0:
            raise ValueError(f"invalid index range or sign balance at k={k}")
        total = sum(s * (fmpz(n).partitions_p() + 2) for n, s in terms)
        if total != -sign:
            raise ValueError(f"Euler identity failed at k={k}")
        if k == 3:
            weights = sorted(int(fmpz(n).partitions_p()) + 2 for n, _ in terms)
            if any(b % a == 0 for a, b in combinations(weights, 2)):
                raise ValueError("the example contains a dividing pair")
        offsets.append((top, sign))
    print(f"Verified {limit} Euler identities with partition numbers from FLINT.")


def check_expansion():
    r, t = sp.symbols("r t", positive=True)
    x = (r + 4*r**2*t + 28*r**3*t**2
         + sp.Rational(4, 3)*r**4*(r**2 + 174)*t**3)
    # Exponentiate the logarithmic equation and clear the denominators.
    left = sp.exp(r - x) * (1 + t*x**2)**3 * (1 - t*(x**2 + 2*x))
    right = (1 - t*x**2)**3 * (1 + t*(x**2 - 2*x))
    for order in range(4):
        if sp.factor(sp.diff(left - right, t, order).subs(t, 0)) != 0:
            raise ValueError(f"implicit equation failed at order {order}")
    # This is t^2 c^2 (f - 1/24). Its cubic coefficient gives the 1/h term.
    regular = 1/(4*x**2) - t/2 + t**2*x**2/4
    cubic = sp.diff(regular, t, 3).subs(t, 0) / 6
    if sp.factor(cubic - 4*r*(r**2 - 9)/3) != 0:
        raise ValueError("incorrect first inverse-lag coefficient")
    print("Verified the cubic expansion and the factor r*(r**2 - 9) symbolically.")


if __name__ == "__main__":
    check_euler_blocks(128)
    check_expansion()
