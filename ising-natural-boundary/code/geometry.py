#!/usr/bin/env python3
"""Tests of the geometric lemmas on islands in Z^d, d >= 2.  Usage: python3 geometry.py

Two sites are *-adjacent if they are corners of a common unit square.  An island is a finite nonempty set V of
sites such that V and its complement are both *-connected.  dV is the set of bonds with exactly one end in V, and
two bonds are linked if they are sides of a common unit square.  I(V) is the set of sites of V with a *-neighbour
outside V, V° is V minus I(V), and O(V) is the set of sites outside V with a *-neighbour in V.  l(V) is the
longest side of the bounding box, counted in sites.  Two islands are separated if they are disjoint and no site
of one is *-adjacent to a site of the other.  They are compatible if they are separated or if one lies in the °
of the other.

  (a) dV is connected through linked bonds.
  (b) Two islands are incompatible if and only if some unit square has a side in dV and a side in dV', and
      then the union of V and V' is *-connected (the last part is tested for the random pairs only).
  (c) If V° is not empty, then l(V°) <= l(V) - 2 and the complement of V° is *-connected.
  (d) |V| <= l(V) |dV| / (2d) and |dV| >= 2(d-1) l(V) + 2.
  (e) |I(V)| <= 3(d-1) |dV|, |O(V)| <= 3(d-1) |dV| and |I(V°)| <= 2d^2 |I(V)|.
  (e+) Sharper than (e): |I(V)| <= d |dV|, |O(V)| <= d |dV| and |I(V°)| <= (2d^2 - 4d + 5) |I(V)|.
  (f) The complement of a finite set is *-connected if and only if all *-components of the set are islands.
      In particular the complement of a union of pairwise separated islands is *-connected.

A set of sites is an integer whose bits are the sites of a box.  The box has one empty layer around it, which
stands for the rest of Z^d.  The first test compares these bit operations with the definitions in coordinates.
The last one replaces *-adjacency by two other relations and checks that the lemmas then fail, as they must.
"""
import random
import sys
import time
from collections import Counter
from functools import reduce
from itertools import combinations, product
from multiprocessing import Pool
from operator import and_, or_

WORKERS = 6
PARTS = 32  # every exhaustive test is cut into this many independent parts


def bits(A):
    """The positions of the bits of A."""
    while A:
        low = A & -A
        yield low.bit_length() - 1
        A ^= low


class Box:
    def __init__(self, *sides):
        self.sides, self.d = sides, len(sides)
        self.step, size = [], 1  # step[i] is the change of position when coordinate i grows by one
        for n in sides:
            self.step.append(size)
            size *= n + 2
        self.size, self.full = size, (1 << size) - 1
        self.inner = [self.position(p) for p in product(*(range(1, n + 1) for n in sides))]
        self.room = sum(1 << s for s in self.inner)
        self.shell = self.full ^ self.room
        pairs = list(combinations(self.step, 2))
        self.star = self.step + [t + s for s, t in pairs] + [t - s for s, t in pairs]
        self.slabs = [[sum(1 << s for s in range(size) if s // t % (n + 2) == c) for c in range(n + 2)]
                      for t, n in zip(self.step, sides)]

    def position(self, p):
        return sum(c * t for c, t in zip(p, self.step))

    def coordinates(self, A):
        return sorted(tuple(s // t % (n + 2) for t, n in zip(self.step, self.sides)) for s in bits(A))

    def cross(self, A):
        """A and its nearest neighbours."""
        return reduce(or_, (A << s | A >> s for s in self.step), A) & self.full

    def grow(self, A):
        """A and its *-neighbours.  A shift out of the box lands in the shell again, which does no harm because
        the shell is *-connected and never meets an island."""
        B = A
        for s in self.star:
            B |= A << s | A >> s
        return B & self.full

    def component(self, seed, A):
        """The part of A that is *-connected to its subset `seed`."""
        while (B := self.grow(seed) & A) != seed:
            seed = B
        return B

    def components(self, A):
        while A:
            piece = self.component(A & -A, A)
            yield piece
            A ^= piece

    def is_open(self, A):
        """Is the complement of A in Z^d *-connected?"""
        rest = self.full ^ A
        return self.component(self.shell, rest) == rest

    def is_island(self, A):
        return A != 0 and self.component(A & -A, A) == A and self.is_open(A)

    def fill(self, A):
        """A together with the finite *-components of its complement."""
        return self.full ^ self.component(self.shell, self.full ^ A)

    def core(self, A):
        """A°, the sites of A without a *-neighbour outside A."""
        return A & ~self.grow(self.full ^ A)

    def longest(self, A):
        """l(A)."""
        sides = []
        for slabs in self.slabs:
            hit = [c for c, slab in enumerate(slabs) if A & slab]
            sides.append(hit[-1] - hit[0] + 1)
        return max(sides)

    def boundary(self, A):
        """dA as d integers: bit p of number i is the bond from p to p + e_i."""
        return [A ^ A >> s for s in self.step]

    def squares(self, A):
        """The unit squares with a side in dA, one block of bits for every pair of directions."""
        D, found = self.boundary(A), 0
        for i, j in combinations(range(self.d), 2):
            sides = D[i] | D[i] >> self.step[j] | D[j] | D[j] >> self.step[i]
            found = found << self.size | sides
        return found

    def is_linked(self, D):
        """Is the bond set D connected through linked bonds?"""
        first = next(i for i in range(self.d) if D[i])
        seen = [0] * self.d
        seen[first] = D[first] & -D[first]
        while True:
            new = list(seen)
            for i, j in combinations(range(self.d), 2):
                s, t = self.step[i], self.step[j]
                square = seen[i] | seen[i] >> t | seen[j] | seen[j] >> s
                new[i] |= D[i] & (square | square << t)
                new[j] |= D[j] & (square | square << s)
            if new == seen:
                return seen == D
            seen = new


class Tally:
    """Counts the cases of every item, keeps the largest ratios and the smallest counterexample."""

    def __init__(self):
        self.cases, self.ratio, self.bad = Counter(), {}, {}

    def check(self, item, ok, box, *sets):
        self.cases[item] += 1
        if not ok:
            self.keep(item, sum(A.bit_count() for A in sets), [box.coordinates(A) for A in sets])

    def keep(self, item, size, example):
        if item not in self.bad or size < self.bad[item][0]:
            self.bad[item] = size, example

    def largest(self, name, value):
        self.ratio[name] = max(value, self.ratio.get(name, 0))

    def add(self, other):
        self.cases += other.cases
        for name, value in other.ratio.items():
            self.largest(name, value)
        for item, (size, example) in other.bad.items():
            self.keep(item, size, example)
        return self


def check_island(box, V, tally):
    d, D = box.d, box.boundary(V)
    m, L, core = sum(b.bit_count() for b in D), box.longest(V), box.core(V)
    rim, halo, inner_rim = V ^ core, box.grow(V) ^ V, core ^ box.core(core)
    i, o, r = rim.bit_count(), halo.bit_count(), inner_rim.bit_count()
    tally.check("a", box.is_linked(D), box, V)
    if core:
        tally.check("c", box.longest(core) <= L - 2 and box.is_open(core), box, V)
    tally.check("d", 2 * d * V.bit_count() <= L * m and m >= 2 * (d - 1) * L + 2, box, V)
    tally.check("e", i <= 3 * (d - 1) * m and o <= 3 * (d - 1) * m and r <= 2 * d * d * i, box, V)
    tally.check("e+", i <= d * m and o <= d * m and r <= (2 * d * d - 4 * d + 5) * i, box, V)
    tally.largest("|I(V)|/|dV|", i / m)
    tally.largest("|O(V)|/|dV|", o / m)
    tally.largest("|I(V°)|/|dV|", r / m)


# ---------------------------------------------------------------- the bit operations against the definitions

def check_bits(sides, seed, count):
    """Compares the methods of Box with the definitions, for random sets of random density."""
    box, rng, tally = Box(*sides), random.Random(seed), Tally()
    d = box.d
    unit = [tuple(int(i == j) for j in range(d)) for i in range(d)]
    planes = list(combinations(range(d), 2))

    def plus(*vectors):
        return tuple(map(sum, zip(*vectors)))

    space = set(product(*(range(-1, n + 3) for n in sides)))  # the box and two layers around it
    squares = {(p, i, j): [p, plus(p, unit[i]), plus(p, unit[j]), plus(p, unit[i], unit[j])]
               for p in space for i, j in planes}  # the corners of every unit square
    near = {p: set() for p in space}
    for corners in squares.values():
        for p in corners:
            if p in near:
                near[p].update(q for q in corners if q != p and q in space)

    def connected(A, neighbours):
        found = {next(iter(A))}
        todo = list(found)
        while todo:
            new = (neighbours(todo.pop()) & A) - found
            found |= new
            todo.extend(new)
        return found == A

    for _ in range(count):
        density = rng.random()
        A = {p for p in product(*(range(1, n + 1) for n in sides)) if rng.random() < density}
        if not A:
            continue
        core = {p for p in A if near[p] <= A}
        around = A.union(*(near[p] for p in A))
        bonds = {(p, i) for p in space for i in range(d) if (p in A) != (plus(p, unit[i]) in A)}
        touched = {}
        for (p, i, j) in squares:
            sides_in_dA = {(p, i), (p, j), (plus(p, unit[j]), i), (plus(p, unit[i]), j)} & bonds
            if sides_in_dA:
                touched[p, i, j] = sides_in_dA
        linked = {b: set() for b in bonds}
        for group in touched.values():
            for b in group:
                linked[b] |= group
        code = sum(1 << box.position(p) for p in A)
        D, found = box.boundary(code), box.squares(code)
        blocks = {(p, *plane) for k, plane in enumerate(reversed(planes))
                  for p in box.coordinates(found >> k * box.size & box.full)}
        agree = (all(len(near[p]) == 2 * d * d for p in A)
                 and set(box.coordinates(box.core(code))) == core
                 and set(box.coordinates(box.grow(code))) == around
                 and {(p, i) for i in range(d) for p in box.coordinates(D[i])} == bonds
                 and blocks == set(touched)
                 and box.is_linked(D) == connected(bonds, linked.get)
                 and box.is_island(code) == (connected(A, near.get) and connected(space - A, near.get))
                 and box.longest(code) == max(max(c) - min(c) + 1 for c in zip(*A)))
        tally.check("bits", agree, box, code)
    return tally


# ---------------------------------------------------------------- all islands in small boxes

def scan(box, base, part):
    """Looks at the subsets of the box that contain the set `base`, and returns the islands among them."""
    tally, islands = Tally(), []
    free = [s for s in box.inner if not base >> s & 1]
    half = len(free) // 2
    low, high = ([sum(1 << s for k, s in enumerate(sites) if n >> k & 1) for n in range(1 << len(sites))]
                 for sites in (free[:half], free[half:]))
    for H in high[part::PARTS]:
        for A in low:
            A |= H | base
            if A:
                pieces = list(box.components(A))
                is_open = box.is_open(A)
                tally.check("f", is_open == all(map(box.is_open, pieces)), box, A)
                if is_open and len(pieces) == 1:
                    islands.append(A)
                    check_island(box, A, tally)
    return islands, tally


def all_pairs(box, islands, part):
    """Item (b) for every pair of islands.  A set of islands is one long integer with a bit per island."""
    tally = Tally()
    start, stop = (len(islands) * p // PARTS for p in (part, part + 1))
    islands = islands[start:]  # pairs with an earlier island belong to an earlier part
    cores = [box.core(V) for V in islands]
    squares = [box.squares(V) for V in islands]

    def owners(sets, bit):
        return int("".join("01"[A >> bit & 1] for A in reversed(sets)), 2)

    with_site = {s: owners(islands, s) for s in box.inner}
    with_core = {s: owners(cores, s) for s in box.inner}
    with_square = {q: owners(squares, q) for q in bits(reduce(or_, squares, 0))}
    every = (1 << len(islands)) - 1

    def inside(S):
        """The islands contained in S."""
        return every & ~reduce(or_, (with_site[s] for s in box.inner if not S >> s & 1), 0) if S else 0

    for k in range(stop - start):
        V = islands[k]
        separated = inside(box.room & ~box.grow(V))
        nested = inside(cores[k]) | reduce(and_, (with_core[s] for s in bits(V)))
        sharing = reduce(or_, (with_square[q] for q in bits(squares[k])))
        wrong = (every ^ (separated | nested) ^ sharing) >> k
        tally.cases["b"] += len(islands) - k
        tally.cases["separated"] += (separated >> k).bit_count()
        tally.cases["nested"] += (nested >> k).bit_count()
        if box.d > 2:
            tally.cases["meeting"] += sum(cubes_meet(box, V, islands[n]) for n in bits(separated >> k << k))
        if wrong:
            W = min((islands[k + n] for n in bits(wrong)), key=int.bit_count)
            tally.keep("b", V.bit_count() + W.bit_count(), [box.coordinates(V), box.coordinates(W)])
    return tally


def cubes_meet(box, V, W):
    """Do the unit cubes around the sites of V and W meet?  Separated islands can do this for d > 2, in d = 3 only
    at vertices of cubes."""
    for s in box.step:
        V |= V << s | V >> s
    return V & W != 0


# ---------------------------------------------------------------- random islands in larger boxes

def random_island(box, rng, room):
    """A random island that starts inside the set `room`.  The four recipes aim at ragged pieces with holes, at
    crosses and balls, at contacts through corners only, and at solid blocks with narrow tunnels."""
    sites = list(bits(room))
    recipe = rng.randrange(4)
    if recipe == 0:
        density = rng.random()
        A = sum(1 << s for s in sites if rng.random() < density)
    elif recipe == 1:
        A = sum(1 << s for s in rng.sample(sites, min(len(sites), rng.randint(1, 4))))
        A = rng.choice([box.cross, box.grow])(A) & room
    elif recipe == 2:
        A = 1 << rng.choice(sites)
        for _ in range(rng.randint(1, 5 * box.d)):
            corner = box.grow(A) & ~box.cross(A) & room
            if corner:
                A |= 1 << rng.choice(list(bits(corner)))
    else:
        A = room
        for _ in range(rng.randint(1, 3)):
            tunnel = 1 << rng.choice(list(bits(box.grow(box.full ^ room) & room)) or sites)
            for _ in range(rng.randint(0, 3 * max(box.sides))):
                A &= ~tunnel
                tunnel = 1 << rng.choice(list(bits(box.grow(tunnel))))
    A = A & box.room or 1 << rng.choice(sites)
    return box.fill(box.component(1 << rng.choice(list(bits(A))), A))


def random_tests(box, seed, count):
    rng, tally = random.Random(seed), Tally()
    for _ in range(count):
        V = random_island(box, rng, box.room)
        assert box.is_island(V)
        check_island(box, V, tally)
        near, core = box.grow(V), box.core(V)
        for room in (box.room, V, core, box.room & ~V, box.room & ~near):
            if room:
                W = random_island(box, rng, room)
                separated = not near & W
                nested = not W & ~core or not V & ~box.core(W)
                sharing = box.squares(V) & box.squares(W) != 0
                joined = box.component(V, V | W) == V | W
                tally.check("b", (separated or nested) != sharing and (joined or not sharing), box, V, W)
                tally.cases["separated"] += separated
                tally.cases["nested"] += nested
                tally.cases["meeting"] += separated and cubes_meet(box, V, W)
        union, free = 0, box.room
        for _ in range(12):
            if free:
                V = random_island(box, rng, free)
                if not V & ~free:
                    union, free = union | V, free & ~box.grow(V)
        tally.check("f", box.is_open(union), box, union)
    return tally


# ---------------------------------------------------------------- the report

def report(title, tally, start):
    """Prints one line for a test and returns the number of failed items."""
    print(f"\n{title}  ({time.time() - start:.0f} s)")
    items = [item for item in ("bits", "a", "b", "c", "d", "e", "e+", "f") if tally.cases[item]]
    verdict = {item: "FAIL" if item in tally.bad else "PASS" for item in items}
    print(" ", "   ".join(f"({item}) {verdict[item]} {tally.cases[item]}" for item in items))
    separated, meeting, nested = (tally.cases[kind] for kind in ("separated", "meeting", "nested"))
    if separated:
        cubes = f" ({meeting} of them with unit cubes that meet)" if meeting else ""
        print(f"  among the pairs in (b): {separated} separated{cubes}, {nested} nested")
    if tally.ratio:
        print("  largest", ", ".join(f"{name} = {value:.3f}" for name, value in tally.ratio.items()))
    for item, (_, example) in tally.bad.items():
        print(f"  smallest counterexample to ({item}):", *example)
    sys.stdout.flush()
    return len(tally.bad)


def all_islands(pool, box, base=0, pairs=True):
    parts = pool.starmap(scan, [(box, base, part) for part in range(PARTS)], 1)
    islands = [V for found, _ in parts for V in found]
    tallies = [tally for _, tally in parts]
    if pairs:
        tallies += pool.starmap(all_pairs, [(box, islands, part) for part in range(PARTS)], 1)
    return len(islands), reduce(Tally.add, tallies, Tally())


def main():
    start, failures = time.time(), 0
    with Pool(WORKERS) as pool:
        jobs = [(sides, seed, count) for sides, count in (((4, 4), 200), ((3, 3, 3), 100), ((2, 3, 2, 2), 25))
                for seed in range(WORKERS)]
        failures += report("Bit operations against the definitions, random sets in d = 2, 3, 4",
                           reduce(Tally.add, pool.starmap(check_bits, jobs, 1), Tally()), start)
        for sides in ((3, 3), (4, 4), (5, 4), (2, 2, 3), (3, 3, 2)):
            count, tally = all_islands(pool, Box(*sides))
            failures += report(f"All {count} islands in the box {' x '.join(map(str, sides))}", tally, start)
        for sides in ((5, 5), (4, 3, 3)):
            box = Box(*sides)
            middle = 1 << box.position([(n + 1) // 2 for n in sides])
            count, tally = all_islands(pool, box, box.grow(middle) ^ middle, pairs=False)
            failures += report(f"All {count} islands in the box {' x '.join(map(str, sides))} that contain the "
                               "*-neighbours of a middle site", tally, start)
        for sides, count in (((9, 9), 6000), ((5, 5, 5), 6000), ((4, 4, 4, 4), 400)):
            jobs = [(Box(*sides), seed, count // 10) for seed in range(10 * WORKERS)]
            tally = reduce(Tally.add, pool.starmap(random_tests, jobs, 1), Tally())
            failures += report(f"Random islands in the box {' x '.join(map(str, sides))}", tally, start)

        print("\nControls with a wrong adjacency, where the items named must fail")
        nearest, cubes = Box(3, 3), Box(2, 2, 2)
        nearest.star = nearest.step
        r, s, t = cubes.step
        cubes.star = cubes.star + [t + s + r, t + s - r, t - s + r, t - s - r]
        for name, box, expected in (("nearest neighbours in place of *-neighbours, 3 x 3", nearest, {"b", "f"}),
                                    ("26 neighbours in place of the 18 *-neighbours, 2 x 2 x 2", cubes, {"a", "b"})):
            bad = all_islands(pool, box)[1].bad
            print(f"  {'PASS' if expected <= set(bad) else 'FAIL'}  {name}")
            for item in sorted(expected & set(bad)):
                print(f"        ({item}) fails for", *bad[item][1])
            failures += not expected <= set(bad)
    print(f"\n{'FAIL' if failures else 'PASS'}: {failures} failed items, {time.time() - start:.0f} s")
    return failures != 0


if __name__ == "__main__":
    sys.exit(main())
