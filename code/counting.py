#!/usr/bin/env python3
"""Numbers of islands, low-temperature series and constants.  Usage: python3 counting.py

The words island, dV and l(V) are defined in geometry.py, and Z_+ in identities.py.

  (a) Let N(m) be the number of islands with |dV| = m and a given bond in dV, and N_0(m) the number of islands
      with |dV| = m that contain the origin.  In d = 2, N(m) <= 3^(m-1) and N_0(m) <= ((m-2)/2) 3^(m-1).
      In d = 3, N(m) <= (12e)^m and N_0(m) <= (m/2) (12e)^m.
  (a+) Sharper than (a): N(m) <= 2 * 3^(m-3) in d = 2, and N_0(m) <= (m-2)/(4(d-1)) N(m) in every d.
  (b) Let P_m(z) be the coefficient of x^m in log Z_+ per site.  In d = 2 the degree of P_m is at most (m/4)^2,
      and P_{4s} has degree s^2 and leading coefficient 1.  In d = 3 the degree of P_m is at most (m/6)^(3/2),
      and P_6 and P_24 have the degrees 1 and 8 and the leading coefficient 1.
  (c) For d = 2 let w = 2 e^-3, a = 0.015 and B = sum over even m >= 4 of ((m-2)/2) 3^(m-1) (w e^a)^m.
      Then B < 1/280, which is also true for the smaller a = 4/280, and 4B <= a and 1/2 + 54/280 < 1.
      For d >= 2 let B_d = sum over m >= 2d of (m/2) 16^-m, a = 4(d-1) B_d and w = 1 / (16 * 6(d-1) e * e^a).
      Then B_d <= 1/29000, 1/d + 6(d-1)(1+2d^2) B_d < 1 and 1/(1500(d-1)) <= w/(2e).
      The sum over n >= 1 of n(n+1) 2 * 4^-(n+1) is at most 3/5, and (3/5)/280 < 1/400.
  (d) The proof of Proposition 5.4.  The sum over j >= 1 of y 16^-y with y = j^(1/2) is below 1.  With B = 1/280
      for d = 2 and B = B_d for d >= 3 we have (0.9 + 4B)/(2d) + 2B * 2d^2 * 3(d-1) <= 1, where the last three
      factors come from Lemma 3.1(b) and (d).  Moreover 2d log 2 - 1/(d-1) >= 1, 2B <= 1 and 1/0.45 <= 3.
"""
import sys
import time
from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import permutations, product
from math import comb, factorial, prod
from multiprocessing import Pool
from operator import or_

from geometry import PARTS, WORKERS, Box, bits, scan

SHIFT = 100  # the series are computed at z = 2^SHIFT, where the coefficients of a polynomial can be read off


# ---------------------------------------------------------------- (a) numbers of islands

def by_growth(d, M):
    """Counts the islands with |dV| <= M up to translation.  Returns the number of islands, of their sites and of
    their bonds in direction 0, each as a Counter over |dV|.

    Every *-connected set grows out of a single site by adding *-neighbours one at a time.  Let S(V) be the sum of
    the sizes of the projections of V along the d axes.  Then |dV| >= 2 S(V), and S never decreases when V grows,
    so a set with 2 S(V) > M can be dropped at once."""
    side = (M - 2) // (2 * (d - 1))  # l(V) <= side because |dV| >= 2(d-1) l(V) + 2
    box = Box(*[side] * d)

    def S(V):
        return sum((reduce(or_, (V >> c * step for c in range(1, side + 1))) & slabs[0]).bit_count()
                   for step, slabs in zip(box.step, box.slabs))

    islands, sites, bonds = Counter(), Counter(), Counter()
    level = {1 << box.position([1] * d)}  # in every set the smallest value of each coordinate is 1
    while level:
        larger = set()
        for V in level:
            D = box.boundary(V)
            m = sum(map(int.bit_count, D))
            if m <= M and box.is_open(V):
                islands[m] += 1
                sites[m] += V.bit_count()
                bonds[m] += D[0].bit_count()
            for s in bits(box.grow(V) ^ V):
                W = V | 1 << s
                for step, slabs in zip(box.step, box.slabs):
                    if W & slabs[0]:
                        W <<= step
                if W not in larger and not W & box.shell and 2 * S(W) <= M:
                    larger.add(W)
        level = larger
    return islands, sites, bonds


def bounding_boxes(d, M):
    """The possible bounding boxes, with the sides in increasing order, of the islands with |dV| <= M.  The
    projection of an island along axis k has at least as many sites as the longest of the other sides."""
    return [sides for sides in product(range(1, M // 2), repeat=d) if list(sides) == sorted(sides)
            and 2 * sum(max(sides[:k] + sides[k + 1:]) for k in range(d)) <= M]


def by_boxes(sides, M, part):
    """The numbers of islands and of their sites once more, from all subsets of a box.  Only islands that touch
    every side of the box count, and they count once for every order of the sides."""
    box, copies = Box(*sides), len(set(permutations(sides)))
    islands, sites = Counter(), Counter()
    for V in scan(box, 0, part)[0]:
        m = sum(map(int.bit_count, box.boundary(V)))
        if m <= M and all(V & slabs[1] and V & slabs[-2] for slabs in box.slabs):
            islands[m] += copies
            sites[m] += copies * V.bit_count()
    return islands, sites


# ---------------------------------------------------------------- (b) the low-temperature series

def partition_function(sides, K):
    """The coefficients of x^0, x^2, ..., x^(2K) in Z_+ of a box, at z = 2^SHIFT.

    Sites are added one at a time.  A site of A with k neighbours among the earlier sites of A contributes z and
    2d - 2k bonds.  A state tells which of the last prod(sides[:-1]) sites belong to A."""
    d, steps = len(sides), [prod(sides[:i]) for i in range(len(sides))]
    mask = (1 << steps[-1]) - 1
    states = {0: [1] + [0] * K}
    for place in product(*(range(n) for n in reversed(sides))):
        earlier = [step - 1 for step, c in zip(steps, reversed(place)) if c]
        new = {}
        for state, Z in states.items():
            power = d - sum(state >> b & 1 for b in earlier)
            for key, term in ((state << 1, Z), (state << 1 | 1, [0] * power + [c << SHIFT for c in Z])):
                key &= mask
                new[key] = [a + b for a, b in zip(new[key], term)] if key in new else term[:K + 1]
        states = new
    return [sum(c) for c in zip(*states.values())]


def series(d, M):
    """The lists of coefficients of (m/2) P_m(z) for m = 0, 2, ..., M, which are integers, and a test.

    log Z_+ of a box is the sum of W(b) over all boxes b in it, and this defines W.  A term of the cluster
    expansion contributes to W(b) only if it is connected through nearest neighbours and spans b.  Its projection
    along axis k then has at least 1 + sum over i != k of (b_i - 1) sites, so W(b) has no power of x below
    2 order(b) with order(b) = d + (d-1) sum(b_i - 1).  This is tested.  Per site, log Z_+ is the sum of W over
    the boxes of all shapes, and those with order <= M/2 are enough."""
    def order(sides):
        return d + (d - 1) * sum(n - 1 for n in sides)

    K, W, total, clean = M // 2, {}, [0] * (M // 2 + 1), True
    for sides in sorted(product(range(1, K + 1), repeat=d), key=sum):
        if order(sides) > K or list(sides) != sorted(sides):
            continue
        Z = partition_function(sides, K)
        w = [0] * (K + 1)  # the coefficients of u (d/du) log Z in powers of u = x^2
        for k in range(1, K + 1):
            w[k] = k * Z[k] - sum(w[j] * Z[k - j] for j in range(1, k))
        for smaller in product(*(range(1, n + 1) for n in sides)):
            if smaller != sides:
                places = prod(n - s + 1 for n, s in zip(sides, smaller))
                w = [a - places * b for a, b in zip(w, W[tuple(sorted(smaller))])]
        clean = clean and not any(w[:order(sides)])
        W[sides] = w
        total = [a + len(set(permutations(sides))) * b for a, b in zip(total, w)]
    return [polynomial(value) for value in total], clean


def polynomial(value):
    """The coefficients of a polynomial from its value at z = 2^SHIFT, if they lie below 2^(SHIFT-1)."""
    coefficients, half = [], 1 << SHIFT - 1
    while value:
        c = (value + half) % (2 * half) - half
        coefficients.append(c)
        value = value - c >> SHIFT
    return coefficients


def onsager(K):
    """The coefficients of u^0, ..., u^K, u = x^2, in log Z_+ per site for d = 2 and z = 1, from Onsager's integral.
    It equals log(1+u) - sum over k >= 1 of binomial(2k, k)^2 y^k / (4k), where y = u (1-u)^2 / (1+u)^4."""
    def times(p, q):
        return [sum(p[i] * q[k - i] for i in range(k + 1)) for k in range(K + 1)]

    y = times(([0, 1, -2, 1] + [0] * K)[:K + 1], [(-1) ** n * comb(n + 3, 3) for n in range(K + 1)])
    result = [Fraction(0)] + [Fraction((-1) ** (k + 1), k) for k in range(1, K + 1)]
    power = [1] + [0] * K
    for k in range(1, K + 1):
        power = times(power, y)
        result = [r - Fraction(comb(2 * k, k) ** 2, 4 * k) * p for r, p in zip(result, power)]
    return result


# ---------------------------------------------------------------- (c) the constants

def exp_bounds(t, n=40):
    """Rational numbers below and above e^t for 0 <= t <= 4."""
    low = sum(Fraction(t) ** k / factorial(k) for k in range(n + 1))
    return low, low + 2 * Fraction(t) ** (n + 1) / factorial(n + 1)


def constants():
    """Every inequality of (c) as a description, its truth value and a decimal value."""
    a = Fraction(15, 1000)
    q = (6 / exp_bounds(3 - a)[0]) ** 2  # an upper bound for (3 w e^a)^2
    B = (q / (1 - q)) ** 2 / 3  # because the sum over k >= 2 of (k-1) q^k is (q / (1-q))^2
    t, dims = Fraction(1, 16), range(2, 51)
    b = {d: t ** (2 * d) * (2 * d - (2 * d - 1) * t) / (2 * (1 - t) ** 2) for d in range(2, 52)}  # B_d
    middle = {d: Fraction(1, d) + 6 * (d - 1) * (1 + 2 * d * d) * b[d] for d in dims}
    inverse = {d: 192 * exp_bounds(2 + 4 * (d - 1) * b[d])[1] for d in dims}  # an upper bound for 2e / ((d-1) w)
    return [
        ("the closed forms of B and B_d agree with their partial sums",
         0 <= B - sum((k - 1) * q ** k for k in range(2, 201)) / 3 < Fraction(1, 10 ** 100)
         and all(0 <= b[d] - sum(m * t ** m / 2 for m in range(2 * d, 401)) < t ** 390 for d in b), ""),
        ("d = 2: B < 1/280", B < Fraction(1, 280), f"B < {float(B):.7f} = 1/{float(1 / B):.1f}"),
        ("d = 2: 4/280 < a and 4B <= a", Fraction(4, 280) < a and 4 * B <= a, f"4B < {float(4 * B):.5f}"),
        ("d = 2: 1/2 + 54/280 < 1", Fraction(1, 2) + Fraction(54, 280) < 1,
         f"and 1/2 + 54B < {float(0.5 + 54 * B):.4f}"),
        ("d = 2, ..., 50: B_d <= 1/29000", max(b.values()) <= Fraction(1, 29000),
         f"the largest is B_{max(b, key=b.get)} = 1/{float(1 / max(b.values())):.1f}"),
        ("d = 2, ..., 50: 1/d + 6(d-1)(1+2d^2) B_d < 1", max(middle.values()) < 1,
         f"the largest value is {float(max(middle.values())):.5f} at d = {max(dims, key=middle.get)}"),
        ("d = 2, ..., 50: 1/(1500(d-1)) <= w/(2e)", max(inverse.values()) <= 1500,
         f"with {float(max(inverse.values())):.2f} in place of 1500 equality holds at d = {max(dims, key=inverse.get)}"),
        ("d > 50: B_{d+1}/B_d = (30d+31)/(256(30d+1)) < 1/170, and (d-1)(1+2d^2) grows at most by 38/9 per step",
         all(b[d + 1] / b[d] == Fraction(30 * d + 31, 256 * (30 * d + 1)) < Fraction(1, 170)
             and 9 * d * (1 + 2 * (d + 1) ** 2) <= 38 * (d - 1) * (1 + 2 * d * d) for d in dims),
         "so B_d, 1/d + 6(d-1)(1+2d^2) B_d and a decrease in d, and d = 2 is the worst case"),
        ("the sum over n of n(n+1) 2 * 4^-(n+1) is 16/27 <= 3/5, and (3/5)/280 < 1/400",
         0 < Fraction(16, 27) - sum(Fraction(2 * n * (n + 1), 4 ** (n + 1)) for n in range(1, 99)) < Fraction(1, 9 ** 9)
         and Fraction(16, 27) <= Fraction(3, 5) and Fraction(3, 5) / 280 < Fraction(1, 400), ""),
    ]


def smoothness():
    """The inequalities of (d), in the same form."""
    t, dims = Fraction(1, 16), range(2, 51)
    # y 16^-y decreases for y >= 1, because log 16 > 1, and l^2 <= j < (l+1)^2 holds for 2l+1 numbers j
    blocks = sum((2 * l + 1) * l * t ** l for l in range(1, 200))
    B = {d: Fraction(1, 280) if d == 2 else t ** (2 * d) * (2 * d - (2 * d - 1) * t) / (2 * (1 - t) ** 2) for d in dims}
    total = {d: (Fraction(9, 10) + 4 * B[d]) / (2 * d) + 2 * B[d] * 2 * d * d * 3 * (d - 1) for d in dims}
    return [
        ("the sum over j of j^(1/2) 16^-(j^(1/2)) is at most 784/3375 < 1",
         exp_bounds(1)[1] < 16 and 0 < Fraction(784, 3375) - blocks < t ** 190, ""),
        ("d = 2, ..., 50: (0.9 + 4B)/(2d) + 12 d^2 (d-1) B <= 1", max(total.values()) <= 1,
         f"the largest value is {float(max(total.values())):.4f} at d = {max(dims, key=total.get)}"),
        ("2d log 2 - 1/(d-1) >= 1 for d = 2, that is e^2 <= 16, and hence for d > 2", exp_bounds(2)[1] <= 16, ""),
        ("2B <= 1 and 1/0.45 <= 3", 2 * max(B.values()) <= 1 and Fraction(100, 45) <= 3, ""),
    ]


# ---------------------------------------------------------------- the report

def report(item, ok, text):
    print(f"  {'PASS' if ok else 'FAIL'}  ({item}) {text}")
    return not ok


def report_islands(d, best, other):
    """The table for one dimension from the longer count `best`, compared with the other count."""
    top = "3^(m-1)" if d == 2 else "(12e)^m"
    print(f"\nIslands in d = {d}: m = |dV|, number up to translation, N(m), N(m)/{top}, N_0(m)")
    ok, sharp = [], []
    for m, count in sorted(best[0].items()):
        N, N0 = Fraction(m * count, d), best[1][m]  # by symmetry dV has on average m/d bonds in every direction
        bound = Fraction(3) ** (m - 1) if d == 2 else (12 * exp_bounds(1)[0]) ** m
        ok.append(N <= bound and N0 <= Fraction(m - 2 if d == 2 else m, 2) * bound)
        sharp.append(N0 <= Fraction(m - 2, 4 * (d - 1)) * N and (d > 2 or N <= 2 * Fraction(3) ** (m - 3)))
        print(f"    {m:2d} {count:7d} {int(N):8d}   {float(N / bound):.1e} {N0:8d}")
    common = sorted(best[0].keys() & other[0].keys())
    return (report("a", all(ok), f"m <= {max(best[0])}") + report("a+", all(sharp), f"m <= {max(best[0])}")
            + report("a", all(best[i][m] == other[i][m] for m in common for i in (0, 1)),
                     f"growth site by site and all subsets of boxes give the same numbers, m <= {max(common)}"))


def main():
    start = time.time()
    with Pool(WORKERS) as pool:
        cubic_growth = pool.apply_async(by_growth, (3, 28))
        flat_growth = pool.apply_async(by_growth, (2, 16))
        flat_series = pool.apply_async(series, (2, 40))
        cubic_series = pool.apply_async(series, (3, 30))
        boxes = {}
        for d, M in ((2, 18), (3, 16)):
            jobs = [(sides, M, part) for sides in reversed(bounding_boxes(d, M)) for part in range(PARTS)]
            found = pool.starmap(by_boxes, jobs, 1)
            boxes[d] = [sum((f[i] for f in found), Counter()) for i in (0, 1)]
        flat_growth, cubic_growth = flat_growth.get(), cubic_growth.get()
        (flat, flat_clean), (cubic, cubic_clean) = flat_series.get(), cubic_series.get()

    failures = report_islands(2, boxes[2], flat_growth) + report_islands(3, cubic_growth, boxes[3])
    failures += report("a", all(d * n == m * grown[0][m] for d, grown in ((2, flat_growth), (3, cubic_growth))
                                for m, n in grown[2].items()), "N(m) is m/d times the number up to translation")

    print("\nThe series for d = 2")  # flat[k] belongs to k P_{2k}
    exact = onsager(20)
    failures += report("b", flat_clean, "W(b) has no power of x below 2 order(b)")
    failures += report("b", all(sum(p) == k * exact[k] for k, p in enumerate(flat)),
                       "P_m(1) agrees with Onsager's formula, m <= 40")
    failures += report("b", all(16 * (len(p) - 1) <= (2 * k) ** 2 for k, p in enumerate(flat) if p),
                       "deg P_m <= (m/4)^2, m <= 40")
    failures += report("b", all(len(flat[2 * s]) == s * s + 1 and flat[2 * s][-1] == 2 * s for s in range(1, 11)),
                       "P_{4s} has degree s^2 and leading coefficient 1, s = 1, ..., 10")
    for k in range(2, 7):
        terms = [f"{Fraction(c, k)} z^{n}" for n, c in enumerate(flat[k]) if c]
        print(f"        P_{2 * k} =", " + ".join(reversed(terms)).replace("+ -", "- "))
    print("\nThe series for d = 3")
    failures += report("b", cubic_clean, "W(b) has no power of x below 2 order(b)")
    failures += report("b", all(216 * (len(p) - 1) ** 2 <= (2 * k) ** 3 for k, p in enumerate(cubic) if p),
                       "deg P_m <= (m/6)^(3/2), m <= 30")
    failures += report("b", all(len(cubic[k]) == n + 1 and cubic[k][-1] == k for k, n in ((3, 1), (12, 8))),
                       "P_6 and P_24 have the degrees 1 and 8 and the leading coefficient 1")

    print("\nThe constants")
    for item, values in (("c", constants()), ("d", smoothness())):
        for text, ok, value in values:
            failures += report(item, ok, text)
            if value:
                print(f"             {value}")
    print(f"\n{'FAIL' if failures else 'PASS'}: {failures} failed items, {time.time() - start:.0f} s")
    return failures != 0


if __name__ == "__main__":
    sys.exit(main())
