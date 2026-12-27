#!/usr/bin/env python3
"""Tests of the identities between partition functions and sums over islands.  Usage: python3 identities.py

The words island, V°, dV, l(V), separated and compatible are defined in geometry.py.  For a finite set W let

  Z_+(W; x, z) = sum over the subsets A of W of x^|dA| z^|A|,     Z_-(W; x, z) = z^|W| Z_+(W; x, 1/z),
  Q_+(W) = Z_+(W; x, z),     Q_-(W) = z^(-|W|) Z_-(W; x, z) = Z_+(W; x, 1/z).

Let the complement of W be *-connected.  The islands below are those contained in W, a family is a finite set of
islands, and the empty family has the product 1.

  (a) Q_s(W) = sum over the families of pairwise separated islands of
               the product over V of x^|dV| z^(s|V|) Q_{-s}(V°),   for s = + and s = -.
  (b) Q_s(W) = sum over the families of pairwise compatible islands of the product over V of K_s(V),
               where K_s(V) = x^|dV| z^(s|V|) Q_{-s}(V°) / Q_s(V°).
  (c) For every n, Z_-(W) = sum over the families B of pairwise separated islands with l > n of
               z^|R| Xi(R') times the product over V in B of x^|dV| Z_+(V°).
      Here R is W without the islands of B, R' is the set of sites of R that are not *-adjacent to an island of B,
      and Xi(R') is the sum over the families of pairwise compatible islands with l <= n contained in R' of the
      product over V of K_-(V).
  (d) For every n and s the sum over the families of pairwise compatible islands with l <= n of the product of
      K_s(V) equals the sum over the families of pairwise separated islands with l <= n of the product of
      x^|dV| z^(s|V|) Q_{-s}(V°).  Here the complement of W need not be *-connected.  (Shapes up to 16 sites.)

All sums are carried out term by term as written, modulo the prime 2^61 - 1 at random x and z.  A false identity
would pass with a probability below 10^-15.  The last two shapes are controls.  Their complements are not
*-connected, and (a) must fail for them.
"""
import random
import sys
import time
from functools import cache, reduce
from multiprocessing import Pool
from operator import and_, or_

from geometry import WORKERS, Box, bits

P = 2 ** 61 - 1

# "/" separates the rows of a picture and a space the layers of a three-dimensional one.
SHAPES = {
    "3 x 3": "###/###/###",
    "3 x 4": "###/###/###/###",
    "4 x 4": "####/####/####/####",
    "L": "##../##../####/####",
    "L with a 3 x 3 block": "####/###./###./#...",
    "U": "##.##/##.##/#####",
    "ring open at a corner": "###/#.#/##.",
    "two squares that touch at a corner": "##../##../..##/..##",
    "two squares at distance two": "##.##/##.##",
    "3 x 3 block and three single sites": "###.#/###../###.#/...#.",
    "2 x 2 x 3": "##/##/## ##/##/##",
    "3 x 3 x 2": "###/###/### ###/###/###",
    "a site with its 18 *-neighbours": ".#./###/.#. ###/###/### .#./###/.#.",
    "two cubes that touch along an edge": "##../##../..##/..## ##../##../..##/..##",
    "two cubes that touch at a vertex":
        "##../##../..../.... ##../##../..../.... ..../..../..##/..## ..../..../..##/..##",
}
CONTROLS = {
    "ring": "###/#.#/###",
    "the 18 *-neighbours of a site": ".#./###/.#. ###/#.#/### .#./###/.#.",
}


def box_sides(picture):
    layers = picture.split()
    rows = layers[0].split("/")
    return (len(rows[0]), len(rows), len(layers))[:3 if len(layers) > 1 else 2]


def subsets(W):
    """The nonempty subsets of W."""
    A = W
    while A:
        yield A
        A = A - 1 & W


def family_sum(allowed, weight, friends):
    """Sum over all families of pairwise friendly islands from the set `allowed` of the product of the weights.
    A set of islands is an integer with one bit per island, and friends(k) is the set of friends of island k."""
    total = 1
    while allowed:
        first = allowed & -allowed
        allowed ^= first
        k = first.bit_length() - 1
        total += weight[k] * family_sum(allowed & friends(k), weight, friends)
    return total % P


class Shape:
    def __init__(self, picture, seed=1):
        self.box = box = Box(*box_sides(picture))
        self.W = W = sum(1 << box.position((c + 1, r + 1, h + 1)[:box.d])
                         for h, layer in enumerate(picture.split()) for r, row in enumerate(layer.split("/"))
                         for c, mark in enumerate(row) if mark == "#")
        rng = random.Random(seed)
        x, z = rng.randrange(2, P), rng.randrange(2, P)
        size = W.bit_count() + 1
        self.x = [pow(x, m, P) for m in range(2 * box.d * size)]
        self.z = {s: [pow(z, s * n, P) for n in range(size)] for s in (1, -1)}

        self.islands = [V for V in subsets(W) if box.is_island(V)]
        self.near = [box.grow(V) for V in self.islands]
        self.core = [box.core(V) for V in self.islands]  # V°
        self.every = (1 << len(self.islands)) - 1
        self.with_site = {s: self.owners(self.islands, s) for s in bits(W)}
        self.with_core = {s: self.owners(self.core, s) for s in bits(W)}
        self.inside = cache(self.inside)
        self.Q = cache(self.Q)

    @staticmethod
    def owners(sets, site):
        return int("0" + "".join("01"[A >> site & 1] for A in reversed(sets)), 2)

    def inside(self, S):
        """The set of islands contained in the subset S of W."""
        return self.every & ~reduce(or_, (self.with_site[s] for s in bits(self.W & ~S)), 0) if S else 0

    def separated(self, k):
        return self.inside(self.W & ~self.near[k])

    def compatible(self, k):
        around = reduce(and_, (self.with_core[s] for s in bits(self.islands[k])))  # islands with island k in their °
        return self.separated(k) | self.inside(self.core[k]) | around

    def bonds(self, A):
        """|dA|."""
        return sum(b.bit_count() for b in self.box.boundary(A))

    def Q(self, s, S):
        """Q_s(S), straight from the definition."""
        return (1 + sum(self.x[self.bonds(A)] * self.z[s][A.bit_count()] for A in subsets(S))) % P

    def weights(self, s):
        """x^|dV| z^(s|V|) Q_{-s}(V°) for every island."""
        return [self.x[self.bonds(V)] * self.z[s][V.bit_count()] * self.Q(-s, core) % P
                for V, core in zip(self.islands, self.core)]

    def K(self, s):
        return [w * pow(self.Q(s, core), -1, P) % P for w, core in zip(self.weights(s), self.core)]

    def item_a(self, s):
        return self.Q(s, self.W) == family_sum(self.every, self.weights(s), self.separated)

    def item_b(self, s):
        return self.Q(s, self.W) == family_sum(self.every, self.K(s), self.compatible)

    def item_c(self, n):
        K = self.K(-1)
        small = sum(1 << k for k, V in enumerate(self.islands) if self.box.longest(V) <= n)

        @cache
        def xi(S):
            return family_sum(self.inside(S) & small, K, self.compatible)

        def sum_over(allowed, R, inner, weight):
            """The terms of B and of all families that extend B by islands from the set `allowed`, where R and
            inner = R' belong to B and `weight` is the product over B."""
            total = weight * self.z[1][R.bit_count()] * xi(inner)
            while allowed:
                first = allowed & -allowed
                allowed ^= first
                k = first.bit_length() - 1
                V = self.islands[k]
                total += sum_over(allowed & self.separated(k), R & ~V, inner & ~self.near[k],
                                  weight * self.x[self.bonds(V)] * self.Q(1, self.core[k]) % P)
            return total % P

        z_minus = self.z[1][self.W.bit_count()] * self.Q(-1, self.W) % P
        return z_minus == sum_over(self.every ^ small, self.W, self.W, 1)


    def item_d(self, n):
        small = sum(1 << k for k, V in enumerate(self.islands) if self.box.longest(V) <= n)
        return all(family_sum(small, self.K(s), self.compatible) == family_sum(small, self.weights(s), self.separated)
                   for s in (1, -1))

    def item_complement(self, _):
        return self.box.is_open(self.W)


def run(job):
    """One item for one shape: is the result as expected, how many islands are there, how many with V° not empty."""
    name, picture, item, argument = job
    shape = Shape(picture)
    expected = name in SHAPES or item == "d"
    result = getattr(shape, "item_" + item)(argument)
    return name, item, argument, result == expected, len(shape.islands), sum(map(bool, shape.core))


def main():
    start, failures, jobs = time.time(), 0, []
    for name, picture in {**SHAPES, **CONTROLS}.items():
        jobs += [(name, picture, "complement", 0), (name, picture, "a", 1), (name, picture, "a", -1)]
        cutoffs = range(max(box_sides(picture)) + 1)
        if name in SHAPES:
            jobs += [(name, picture, "b", 1), (name, picture, "b", -1)]
            jobs += [(name, picture, "c", n) for n in cutoffs]
        if picture.count("#") <= 16:
            jobs += [(name, picture, "d", n) for n in cutoffs]
    jobs.sort(key=lambda job: -job[1].count("#"))  # the long ones first
    with Pool(WORKERS) as pool:
        results = pool.map(run, jobs, 1)
    for name, picture in {**SHAPES, **CONTROLS}.items():
        mine = [r[1:] for r in results if r[0] == name]
        print(f"\n{name}: {picture.count('#')} sites, {mine[0][3]} islands, {mine[0][4]} with V° not empty")
        cutoffs = f"n = 0, ..., {max(box_sides(picture))}"
        for item, text in (("complement", "is *-connected"), ("a", "s = +1, -1"), ("b", "s = +1, -1"), ("c", cutoffs),
                           ("d", cutoffs + ", s = +1, -1")):
            bad = [r[1] for r in mine if r[0] == item and not r[2]]
            if any(r[0] == item for r in mine):
                text += ": false, as it must be for this control" if name in CONTROLS and item != "d" else ""
                text += f"  WRONG for {bad}" if bad else ""
                print(f"  {'FAIL' if bad else 'PASS'}  ({item}) {text}")
                failures += len(bad) > 0
    print(f"\n{'FAIL' if failures else 'PASS'}: {failures} failed items, {time.time() - start:.0f} s")
    return failures != 0


if __name__ == "__main__":
    sys.exit(main())
