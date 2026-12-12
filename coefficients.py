"""Exact coefficients of the signed-sum product. Python 3.10+; standard library."""

from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, prod


def _check(parts, length=None):
    if length is not None and len(parts) != length:
        raise ValueError(f"expected {length} entries")
    if any(type(x) is not int or x < 0 for x in parts):
        raise ValueError("expected nonnegative integers")


def _integer(q):
    if q.denominator != 1:
        raise ArithmeticError(f"expected integer, found {q}")
    return q.numerator


def _divide(a, b):
    q, r = divmod(a, b)
    if r:
        raise ArithmeticError(f"{a} not divisible by {b}")
    return q


@cache
def _rising(a, k):
    return prod(a + i for i in range(k))


@cache
def _small(parts):
    # parts is sorted, has length four, and has positive even sum.
    s = sum(parts) // 2
    b = Fraction(1, 2) - s
    base = factorial(2*s) * _rising(b, 2*s) / prod(
        factorial(v) * _rising(b, v) for v in parts
    )
    if not parts[0]:
        return _integer(base)
    a, m = b - 1, s // 2
    # Evaluate the displayed 7F6 itself, independent of the Legendre expansion.
    upper = (a, 1 + a/2, -m) + tuple(-v for v in parts)
    lower = (a/2, 1 + a + m) + tuple(1 + a + v for v in parts)
    series = sum(
        Fraction(prod(_rising(u, r) for u in upper),
                 factorial(r) * prod(_rising(v, r) for v in lower))
        for r in range(parts[0] + 1)
    )
    return _integer(base * series)


def four(parts):
    """For sum(parts) = 4m, return [x^(2 parts)] Q_4^m.

    If there is a zero entry, any positive even total 2s is allowed,
    giving the three-variable formula for Q_3^s.
    """
    parts = tuple(parts)
    _check(parts, 4)
    total = sum(parts)
    if not total or total % 2 or (min(parts) and total % 4):
        raise ValueError("need total 4m, or 2s if an entry is zero (m,s > 0)")
    return _small(tuple(sorted(parts)))


@cache
def _kernel(r, t, v):
    # [z^(2v)] (1+z)^(2r) (1-z)^(2t)
    return sum((-1)**j * comb(2*t, j) * comb(2*r, 2*v - j)
               for j in range(max(0, 2*v-2*r), min(2*t, 2*v)+1))


def five(parts):
    """Evaluate the convolution for Q_5^m using the final pair of entries."""
    parts = tuple(parts)
    _check(parts, 5)
    total = sum(parts)
    if not total or total % 8:
        raise ValueError("need total 8m for m > 0")
    result = 0
    for mu in _box(parts[:3]):
        nu = tuple(x-y for x, y in zip(parts, mu))
        r, t = total//2 - sum(mu), total//2 - sum(nu)
        if min(r, t) >= 0:
            result += four(mu + (r,)) * four(nu + (t,)) * _kernel(r, t, parts[4])
    return result


def _box(alpha):
    return product(*(range(x+1) for x in alpha))


@cache
def _weight(beta):
    return _divide(factorial(2*sum(beta)), prod(factorial(2*x) for x in beta))


@cache
def _euler(N, alpha):
    # Use an iterative table to avoid a recursion limit on the total degree.
    # Any strict subvector occurs earlier in the Cartesian product. Permuting
    # coordinates and dropping zeros preserve the value for a fixed N.
    values = {(): 1}
    for index in _box(alpha):
        key = tuple(sorted(x for x in index if x))
        if key in values:
            continue
        acc = 0
        for beta in _box(key):
            if any(beta):
                rest = tuple(sorted(x-y for x, y in zip(key, beta) if x != y))
                acc += _weight(tuple(sorted(beta))) * values[rest]
        values[key] = _divide(-N * acc, sum(key))
    return values[alpha]


def coefficient(parts, pivot=None):
    """Return [x^(2 parts)] Q_n, with n = len(parts).

    A zero-based pivot forces the log recurrence and sets that variable to 1.
    By default, use the closed form for up to four positive entries.
    For large balanced inputs the box of subindices can be very large.
    """
    parts = tuple(parts)
    _check(parts)
    n = len(parts)
    if n < 3:
        raise ValueError("need at least three variables")
    if pivot is not None and (type(pivot) is not int or not 0 <= pivot < n):
        raise ValueError("pivot out of range")
    N = 1 << (n-2)
    if sum(parts) != N:
        return 0
    if pivot is None:
        support = tuple(x for x in parts if x)
        if len(support) <= 2:
            return (-1)**support[0] * comb(N, support[0])
        if len(support) <= 4:
            return four(support + (0,)*(4-len(support)))
        pivot = parts.index(max(parts))
    return _euler(N, tuple(sorted(x for i, x in enumerate(parts) if i != pivot and x)))


if __name__ == "__main__":
    parser = ArgumentParser(description="Compute [x^(2 lambda)] Q_n exactly.")
    parser.add_argument("parts", type=int, nargs="+", help="n nonnegative half-exponents")
    args = parser.parse_args()
    try:
        print(coefficient(args.parts))
    except ValueError as error:
        parser.error(str(error))
