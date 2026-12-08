"""Exact-rational conditional expectation and actual collision loss.

The deterministic selector returns None if the initial certificate is not
below one. The proof, not this program, establishes its eventual bound.
"""
from fractions import Fraction
from math import ceil, comb


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def edge_classes(n):
    for d in range(1, n):
        for bit in (0, 1):
            yield [(i, i + d) for i in range(n - d) if (i // d) % 2 == bit]


def weight_moment(fixed, slots):
    """Unnormalized sum of I(3S) over all allowed completions."""
    answer = 0
    free_before = 0
    free_total = fixed.count(-1)
    selected_after = fixed.count(1)
    for i, mark in enumerate(fixed):
        if mark == 1:
            selected_after -= 1
        if mark != 0:
            must_include = mark == -1
            higher = free_total - free_before - must_include
            remaining = slots - must_include
            subtotal = sum(
                choose(higher, t) * choose(free_before, remaining - t) * (1 << t)
                for t in range(higher + 1)
            )
            answer += (3 * i + 1) * (1 << selected_after) * subtotal
        free_before += mark == -1
    return answer


def matching_moment(fixed, slots, edges, eta):
    """Unnormalized sum of (1 + eta)^X for a disjoint-edge matching."""
    m = fixed.count(-1)
    # Aggregate integral counts; an endpoint is used by at most one edge.
    zeros = ones = twos = 0
    for i, j in edges:
        a, b = fixed[i], fixed[j]
        if a == 0 or b == 0:
            continue
        unfixed = (a == -1) + (b == -1)
        zeros += unfixed == 0
        ones += unfixed == 1
        twos += unfixed == 2
    powers = [Fraction(1)]
    for _ in range(ones + twos):
        powers.append(powers[-1] * eta)
    answer = Fraction(0)
    for a in range(min(ones, slots) + 1):
        for b in range(min(twos, (slots - a) // 2) + 1):
            t = a + 2 * b
            answer += choose(ones, a) * choose(twos, b) * powers[a + b] * choose(m - t, slots - t)
    return (1 + eta) ** zeros * answer


def make_selector(w, density=Fraction(7, 3), theta=Fraction(43, 100)):
    """Find a certified selector, or return None at widths below the proof's regime."""
    if w <= 0 or density <= 1 or not 1 / density < theta < 1:
        raise ValueError("need w > 0, density > 1 and 1/density < theta < 1")
    n = ceil(density * w)
    p = Fraction(w, n)
    delta = theta - 1 / density
    eta = min(Fraction(1), delta / 4)
    q = 1 + eta
    matchings = [(edges, q ** ceil(len(edges) * p * p + delta * w / 2))
                 for edges in edge_classes(n)]
    cutoff = (56 if density == Fraction(7, 3) else 24 * (density + 1)) * (1 << w)
    fixed = [-1] * n
    slots = w

    def conditional():
        total = choose(fixed.count(-1), slots)
        if not total:
            raise ValueError("infeasible partial support")
        budget = Fraction(weight_moment(fixed, slots), cutoff)
        budget += sum((matching_moment(fixed, slots, edges, eta) / qk
                       for edges, qk in matchings), Fraction(0))
        return budget / total

    mean = conditional()
    if mean >= 1:
        return None
    for i in range(n):
        if slots == n - i:
            fixed[i] = 1
            slots -= 1
            continue
        fixed[i] = 0
        next_mean = conditional()
        if next_mean > mean:
            if slots == 0:
                raise ArithmeticError("conditional mean identity failed")
            fixed[i] = 1
            slots -= 1
            next_mean = conditional()
            if next_mean > mean:
                raise ArithmeticError("both conditional means increased")
        mean = next_mean
    result = [i for i, bit in enumerate(fixed) if bit]
    support = set(result)
    if len(result) != w or any(
        sum(i + d in support for i in result) >= theta * w for d in range(1, n)
    ):
        raise ArithmeticError("overlap certificate failed")
    if sum((3 * i + 1) << (w - j - 1) for j, i in enumerate(result)) > cutoff:
        raise ArithmeticError("weight certificate failed")
    return result


def collision_loss(selectors):
    """Exact I-G from a union of actual earlier supports, weighted by their minima."""
    t = sorted(set(selectors))
    if not t:
        return 0
    s = set(t)
    earlier = set()
    for d in sorted({j - i for i in t for j in t if i < j}):
        overlap = [i for i in t if i + d in s]
        for mask in range(1, 1 << len(overlap)):
            earlier.add(tuple(x for j, x in enumerate(overlap) if mask >> j & 1))
    return sum(v[0] + 1 for v in earlier)
