"""Droplet polynomials of the square-lattice Ising model.

The pressure is 2 beta + h + sum_m x^m P_m(z) with x = exp(-2 beta), z = exp(-2 h).
droplet_polynomials(M) returns {m: {power of z: coefficient}} for all m <= M, exactly.
Method: log Z_+ of the a by b box is the sum of W(a', b') over all boxes that fit into it, and W(a, b) = O(x^(2a+2b)).
"""
from fractions import Fraction
from math import comb
import sys


def box(a, b, M):
    """Z_+ of the a by b box up to x^M, as a list over powers of x^2 of {power of z: coefficient}."""
    size = 1 << a
    ones = [bin(s).count('1') for s in range(size)]
    vertical = [bin((s << 1) ^ s).count('1') for s in range(size)]      # broken bonds in one column, plus spins outside
    state = {0: {(0, 0): 1}}
    for column in range(b + 1):
        new = {}
        for s, poly in state.items():
            for t in (range(size) if column < b else (0,)):
                step = ones[s ^ t] + vertical[t]
                for (m, n), c in poly.items():
                    if m + step <= M:
                        target = new.setdefault(t, {})
                        key = (m + step, n + ones[t])
                        target[key] = target.get(key, 0) + c
        state = new
    out = [{} for _ in range(M // 2 + 1)]
    for (m, n), c in state[0].items():
        out[m // 2][n] = out[m // 2].get(n, 0) + c
    return out


def logarithm(A):
    """log of a power series with constant term 1, from k L_k = k A_k - sum_j j L_j A_(k-j)."""
    L = [{} for _ in A]
    for k in range(1, len(A)):
        r = {n: Fraction(k * c) for n, c in A[k].items()}
        for j in range(1, k):
            for n, c in L[j].items():
                for p, e in A[k - j].items():
                    r[n + p] = r.get(n + p, 0) - j * c * e
        L[k] = {n: c / k for n, c in r.items() if c}
    return L


def droplet_polynomials(M=16):
    half = M // 2
    W, total = {}, [{} for _ in range(half + 1)]

    def add(target, source, factor):
        for i, poly in enumerate(source):
            for n, c in poly.items():
                target[i][n] = target[i].get(n, 0) + factor * c

    for perimeter in range(2, half + 1):
        for a in range(1, perimeter // 2 + 1):
            b = perimeter - a
            w = logarithm(box(a, b, M))
            for a2 in range(1, a + 1):
                for b2 in range(1, b + 1):
                    if (a2, b2) != (a, b):
                        add(w, W[min(a2, b2), max(a2, b2)], -(a - a2 + 1) * (b - b2 + 1))
            W[a, b] = w
            add(total, w, 1 if a == b else 2)
    return {2 * i: {n: c for n, c in poly.items() if c} for i, poly in enumerate(total) if i}


def onsager(M):
    """Coefficients of the pressure at h = 0, without 2 beta, from Onsager's solution:
    log(1 + x^2) - sum_j C(2j, j)^2 k^(2j) / (4j) with k = x (1 - x^2) / (1 + x^2)^2. Lists over powers of x^2."""
    half = M // 2

    def times(a, b):
        return [sum(a[i] * b[n - i] for i in range(n + 1)) for n in range(half + 1)]

    inverse = [(-1) ** i for i in range(half + 1)]                       # 1 / (1 + x^2)
    square = times(inverse, inverse)
    numerator = ([0, 1, -2, 1] + [0] * half)[:half + 1]                 # x^2 (1 - x^2)^2
    k2 = times(numerator, times(square, square))
    out = [Fraction(0)] + [Fraction((-1) ** (i + 1), i) for i in range(1, half + 1)]
    power = [1] + [0] * half
    for j in range(1, half + 1):
        power = times(power, k2)
        out = [c - Fraction(comb(2 * j, j) ** 2, 4 * j) * q for c, q in zip(out, power)]
    return {2 * i: c for i, c in enumerate(out)}


if __name__ == '__main__':
    M = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    ok, exact = True, onsager(M)
    for m, poly in droplet_polynomials(M).items():
        same = sum(poly.values()) == exact[m]
        ok &= same
        if not poly:
            continue
        degree = max(poly)
        good = 16 * degree <= m * m and (m % 4 or (degree == (m // 4) ** 2 and poly[degree] == 1))
        ok &= bool(good)
        print('m = %2d  degree %2d  bound %5.2f  leading coefficient %s  P_m(1) = %s as in Onsager\'s solution  %s'
              % (m, degree, m * m / 16, poly[degree], sum(poly.values()), 'PASS' if good and same else 'FAIL'))
    sys.exit(not ok)
