"""Exact test of Lemma 8.1 in dimension 2, through x^12.

Computes the truncated free energies f_+^(n), f_-^(n) for n = 2, 3 from all
configurations in small boxes, solves D_n = u for the moving centre
h = -u/2 + Y, and expands the k-th derivative of the pressure at this centre.
Keys (m, j) mean x^m z^j, or x^m v^j with v = exp(u) = exp(-1/n + i c).
All numbers are fractions. A second computation uses Lagrange inversion.
Run: python3 strength.py (less than a second)
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import factorial

M = 12
ONE = {(0, 0): Q(1)}


def add(*terms):
    out = defaultdict(Q)
    for scale, series in terms:
        for key, value in series.items():
            out[key] += scale * value
    return {key: a for key, a in out.items() if a}


def mul(a, b):
    out = defaultdict(Q)
    for (m, j), x in a.items():
        for (r, i), y in b.items():
            if m + r <= M:
                out[m+r, j+i] += x * y
    return {key: a for key, a in out.items() if a}


def dh(a, k):
    return {(m, j): x * (-2*j)**k for (m, j), x in a.items() if j or not k}


def row(a, m):
    return {j: x for (r, j), x in sorted(a.items()) if r == m}


def outer_size(box, minus, w, h):
    # Remove the plus component connected to the exterior by king moves.
    def flood(unseen, seeds):
        stack = list(seeds)
        seen = set()
        while stack:
            i, j = stack.pop()
            if (i, j) in unseen:
                unseen.remove((i, j))
                seen.add((i, j))
                stack.extend((i+u, j+v) for u, v in product((-1, 0, 1), repeat=2))
        return seen

    rim = {p for p in box if p[0] in (0, w-1) or p[1] in (0, h-1)}
    left = box - flood(box - minus, rim)
    longest = 0
    while left:
        island = flood(left, [next(iter(left))])
        for axis in zip(*island):
            longest = max(longest, max(axis) - min(axis) + 1)
    return longest


def box_logs(w, h):
    sites = list(product(range(w), range(h)))
    box = set(sites)
    # Start with Xi - 1. None denotes the full plus partition function.
    sums = {n: defaultdict(Q) for n in (None, 2, 3)}
    for mask in range(1, 1 << len(sites)):
        minus = {v for i, v in enumerate(sites) if mask & (1 << i)}
        m = sum((i+u, j+v) not in minus for i, j in minus
                for u, v in ((1, 0), (-1, 0), (0, 1), (0, -1)))
        if m > M:
            continue
        size = outer_size(box, minus, w, h)
        for n, t in sums.items():
            if n is None or size <= n:
                t[m, len(minus)] += 1
    logs = {}
    for n, t in sums.items():
        power, terms = t, []
        for i in range(1, M//4 + 1):
            terms.append((Q((-1)**(i+1), i), power))
            power = mul(power, t)
        logs[n] = add(*terms)
    return logs


def free_energies():
    # A support of width a, height b has (w-a+1)_+ (h-b+1)_+ placements.
    # Two backward differences in each direction isolate its contribution.
    # Every contributing cluster has a+b <= M/2, including repeated members.
    boxes = {(w, h): box_logs(w, h) for w in range(1, M//2)
             for h in range(1, M//2 - w + 1)}
    result = {}
    for n in (None, 2, 3):
        diff = list(enumerate((1, -2, 1)))
        result[n] = add(*((a*b, boxes[w-i, h-j][n]) for w, h in boxes
                          for i, a in diff for j, b in diff if w > i and h > j))
    return result


def shift(f, y):
    # Taylor expansion of f(h0 + y) with h0 = -u/2. Both series start at x^4.
    result, power = f, ONE
    for r in range(1, M//4):
        power = mul(power, y)
        result = add((1, result), (Q(1, factorial(r)), mul(dh(f, r), power)))
    return result


def lagrange(g, delta):
    # Independent composition check by Lagrange inversion for y = t delta(h0+y).
    result, power = g, ONE
    for r in range(1, M//4):
        power = mul(power, delta)
        term = dh(mul(dh(g, 1), power), r-1)
        result = add((1, result), (Q(1, factorial(r)), term))
    return result


def main():
    f = free_energies()
    assert row(f[None], 8) == {2: Q(-5, 2), 3: 6, 4: 1}
    for n in (2, 3):
        plus = f[n]
        minus = {(m, -j): a for (m, j), a in plus.items()}
        delta = add((Q(1, 2), minus), (Q(-1, 2), plus))
        y = {}
        for _ in range(M//4):
            y = shift(delta, y)
        assert y == shift(delta, y)
        for m in range(M+1):        # Y is admissible: exponents at most (m/4)^2
            assert all(16*abs(j) <= m*m for j in row(y, m))
        assert row(plus, 8) == {2: Q(-5, 2), 3: 2*n, 4: 1}
        for k in (0, 1, 5, 8, 12):
            g = add((Q(1, factorial(k)), dh(f[None], k)))
            a = shift(g, y)
            assert a == lagrange(g, delta)
            for s in (2, 3):
                m, top = 4*s, s*s
                coeffs = row(a, m)
                assert all(abs(j) <= top for j in coeffs)
                assert coeffs[top] == Q((-2*top)**k, factorial(k))
                print(f"PASS n={n} s={s} k={k}: highest frequency {top}, "
                      f"amplitude {coeffs[top]} * exp(-{top}/{n})")


if __name__ == "__main__":
    main()
