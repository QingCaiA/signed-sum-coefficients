"""Cross-check the formulas against the defining product using only integers."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, prod

from coefficients import coefficient, five, four


def check(actual, expected, case):
    if actual != expected:
        raise AssertionError(f"{case}: got {actual}, expected {expected}")


def direct(n):
    """Multiply all 2^(n-1) linear factors, including every intermediate odd term."""
    degree = 1 << (n-1)
    base = degree + 1
    # Encode all n exponents as digits. No component can reach the base.
    digits = tuple(base**i for i in range(n))
    poly = {0: 1}
    for signs in product((-1, 1), repeat=n-1):
        terms = tuple(zip(digits, signs + (1,)))
        new = {}
        for key, value in poly.items():
            for step, sign in terms:
                k = key + step
                new[k] = new.get(k, 0) + sign * value
        poly = {k: v for k, v in new.items() if v}
    result = {}
    for key, value in poly.items():
        powers = tuple(key // d % base for d in digits)
        check(sum(powers), degree, ("degree", n, powers))
        check(any(e % 2 for e in powers), False, ("odd exponent", n, powers))
        result[tuple(e//2 for e in powers)] = value
    check(len(result), comb(degree//2 + n-1, n-1), ("support", n))
    return result


def multiply(left, right):
    out = {}
    for a, u in left.items():
        for b, v in right.items():
            k = tuple(x+y for x, y in zip(a, b))
            out[k] = out.get(k, 0) + u*v
    return {k: v for k, v in out.items() if v}


def splits(parts):
    for i, j in combinations(range(5), 2):
        yield tuple(x for k, x in enumerate(parts) if k not in (i, j)) + (parts[i], parts[j])


def v2(x):
    x = abs(x)
    if not x:
        raise ValueError("expected nonzero argument")
    return (x & -x).bit_length() - 1


def partition_terms(N, alpha, lower=None):
    """Literal multiplicity sum for small boxes, in lexicographic vector order."""
    if not any(alpha):
        yield 0, Fraction(1)
        return
    for beta in product(*(range(x+1) for x in alpha)):
        k = sum(beta)
        if not k or (lower is not None and beta <= lower):
            continue
        weight = Fraction(-N * factorial(2*k), k * prod(factorial(2*y) for y in beta))
        limit = min(x//y for x, y in zip(alpha, beta) if y)
        for mult in range(1, limit+1):
            tail = tuple(x-mult*y for x, y in zip(alpha, beta))
            for q, value in partition_terms(N, tail, beta):
                yield q+mult, value * weight**mult / factorial(mult)


def check_precision(raw):
    count = 0
    for n in range(3, 6):
        for lam in sorted({tuple(sorted(k)) for k in raw[n]}):
            for j in range(n):
                alpha = lam[:j] + lam[j+1:]
                bound = sum(x.bit_count() for x in lam)-1
                layers = [Fraction(0)] * (1+sum(alpha))
                for q, term in partition_terms(sum(lam), alpha):
                    order = v2(term.numerator) - v2(term.denominator)
                    if order < bound + q - 1:
                        raise AssertionError(("precision", lam, j, q, term))
                    layers[q] += term
                    count += 1
                check(sum(layers), raw[n][lam], ("multiplicity sum", lam, j))
                if lam == (1, 1, 1, 1, 4) and j == 4:
                    check(layers, [0, -5040, 9408, -9216, 4096], "worked example")
    print(f"Q_3 to Q_5: {count} individual terms checked for 2-adic precision")


def run():
    raw = {}
    for n in range(3, 7):
        raw[n] = direct(n)
        for lam, target in raw[n].items():
            check(coefficient(lam), target, ("default", lam))
            check(coefficient(lam, lam.index(max(lam))), target, ("Euler", lam))
            check(v2(target), sum(x.bit_count() for x in lam)-1, ("valuation", lam))
        # Try each pivot on every permutation class, including zero pivots.
        reps = {tuple(sorted(k)) for k in raw[n]}
        for lam in reps:
            for j in range(n):
                check(coefficient(lam, j), raw[n][lam], ("pivot", lam, j))
        print(f"Q_{n}: {len(raw[n])} ordered coefficients, {len(reps)} symmetry classes")

    check_precision(raw)
    for n, limit in [(3, 9), (4, 12), (5, 2)]:
        poly = {(0,)*n: 1}
        total = cases = 0
        for exponent in range(1, limit + 1):
            poly = multiply(poly, raw[n])
            degree = exponent * (1 << (n-2))
            # Include any missing monomial as a zero, even for non-dyadic powers.
            for lam in compositions(degree, n):
                target = poly.get(lam, 0)
                if n < 5:
                    check(four(lam + (0,)*(4-n)), target, ("closed form", exponent, lam))
                else:
                    check(five(lam), target, ("convolution", exponent, lam))
                    if tuple(sorted(lam)) == lam:
                        for variant in splits(lam):
                            check(five(variant), target, ("pair", exponent, variant))
                            cases += 1
                total += 1
        extra = f", {cases} pair checks" if cases else ""
        print(f"Q_{n}^m, m=1..{limit}: {total} ordered coefficients{extra}")

    check(coefficient((1, 1, 1, 1)), -40, "first interior coefficient")
    check(coefficient((2, 2, 2, 2, 0)), 2008, "second diagonal coefficient")
    check(coefficient((1, 1, 1)), 0, "wrong degree")
    check(coefficient((1024, 1024) + (0,)*11), comb(2048, 1024), "large sparse")
    for pivot in (-1, 4, 0.5, True):
        try:
            coefficient((1, 1, 1, 1), pivot)
        except ValueError:
            continue
        raise AssertionError(f"accepted invalid pivot {pivot}")
    print("All exact checks passed.")


def compositions(total, length):
    if length == 1:
        yield (total,)
    else:
        for x in range(total+1):
            for rest in compositions(total-x, length-1):
                yield (x,) + rest


if __name__ == "__main__":
    run()
