"""Exact check of the algebra in Sections 2, 3 and 5.4 with rational numbers.

Finite rings Z_n with n odd take the place of Z^d. Every identity below is an
identity for real symmetric matrices, so it can be tested exactly on them.
"""
import random
from fractions import Fraction as Q

rng = random.Random(90744)


def solve(a, rhs):
    """Gaussian elimination over the rationals; None if a is singular."""
    n = len(a)
    m = [row[:] + [r] for row, r in zip(a, rhs)]
    for c in range(n):
        p = next((r for r in range(c, n) if m[r][c] != 0), None)
        if p is None:
            return None
        m[c], m[p] = m[p], m[c]
        inv = 1 / m[c][c]
        m[c] = [v * inv for v in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [v - f * w for v, w in zip(m[r], m[c])]
    return [row[n] for row in m]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def apply(h, u):
    return [dot(row, u) for row in h]


def boundary(h, e, values):
    """The vector with the given values on some sites that solves
    (h - e) u = 0 at all other sites, and the values of (h - e) u there."""
    n = len(h)
    rest = [i for i in range(n) if i not in values]
    a = [[h[i][j] - (e if i == j else 0) for j in rest] for i in rest]
    rhs = [-sum(h[i][k] * v for k, v in values.items()) for i in rest]
    sol = solve(a, rhs)
    assert sol is not None
    u = [Q(0)] * n
    for i, s in zip(rest, sol):
        u[i] = s
    for k, v in values.items():
        u[k] = Q(v)
    hu = apply(h, u)
    return u, {k: hu[k] - e * u[k] for k in values}


def matrix(kernel, pot):
    n = len(pot)
    return [[kernel[min((i - j) % n, (j - i) % n)] + (pot[i] if i == j else 0)
             for j in range(n)] for i in range(n)]


def small(lo, hi):
    return Q(rng.randint(lo * 97, hi * 97), 97)


def trial(n):
    a = [Q(0)] + [Q(1, r) for r in range(1, n // 2 + 1)]
    k0 = [Q(0)] + [Q(rng.randint(-5, 5), 10 * r) for r in range(1, n // 2 + 1)]
    eps = [rng.choice((-1, 1)) for _ in a]
    pot = [small(-1, 1) for _ in range(n)]
    x = rng.randint(1, n // 2)
    e, e2 = Q(rng.randint(-300, 300), 211), Q(rng.randint(-300, 300), 223)
    ker = [k0[r] + a[r] * eps[r] for r in range(len(a))]
    h = matrix(ker, pot)

    # One site: (2.1) and (2.2).
    p0, r0 = boundary(h, e, {0: 1})
    px, rx = boundary(h, e, {x: 1})
    c0, cx = pot[0] - r0[0], pot[x] - rx[x]
    q0, s0 = boundary(h, e2, {0: 1})
    assert (pot[0] - s0[0]) - c0 == (e2 - e) * dot(p0, q0)

    # Two sites: (2.3) to (2.7), and independence of V_0 and V_x.
    b0, m0 = boundary(h, e, {0: 1, x: 0})
    bx, mx = boundary(h, e, {0: 0, x: 1})
    b = m0[x]
    assert b == mx[0]
    dx = pot[x] - mx[x]
    t, r = p0[x], px[0]
    assert all(u == (v - t * w) / (1 - t * r) for u, v, w in zip(b0, p0, px))
    assert all(u == (v - r * w) / (1 - t * r) for u, v, w in zip(bx, px, p0))
    assert pot[x] - dx == (pot[x] - cx) / (1 - t * r) and dx == cx + r * b
    assert t == -b / (pot[x] - dx)
    share = t * t / dot(p0, p0)
    v = pot[x] - dx
    assert share >= b * b / (2 * dot(b0, b0) * v * v + 2 * dot(bx, bx) * b * b)
    changed = pot[:]
    changed[0], changed[x] = small(-3, 3), small(-3, 3)
    g = matrix(ker, changed)
    b0c, m0c = boundary(g, e, {0: 1, x: 0})
    assert b0c == b0 and m0c[x] == b

    # Section 3: change of one sign, and the same for one pair of sites.
    eps2 = eps[:]
    eps2[x] = -eps2[x]
    h2 = matrix([k0[r] + a[r] * eps2[r] for r in range(len(a))], pot)
    b0p, m0p = boundary(h2, e, {0: 1, x: 0})
    delta = -2 * a[x] * eps[x]
    pairing = sum(b0p[y] * (bx[(y - x) % n] + bx[(y + x) % n]) for y in range(n))
    assert m0p[x] - b == delta * pairing
    h3 = [row[:] for row in h]
    h3[0][x] += delta
    h3[x][0] += delta
    assert boundary(h3, e, {0: 1, x: 0})[1][x] - b == delta

    # Lemma 5.6: the solution of (H - E) phi = delta_0 from the site x.
    phi = [w / (pot[0] - c0) for w in p0]
    assert [w - e * z for w, z in zip(apply(h, phi), phi)] == [1] + [0] * (n - 1)
    zeta = px[0] / (pot[x] - cx)
    assert phi[x] == zeta
    u = [w - zeta * z for w, z in zip(phi, px)]
    rest = [i for i in range(n) if i != x]
    assert u[x] == 0
    assert all(dot(h[i], u) - e * u[i] == (1 if i == 0 else 0) for i in rest)
    return 1


if __name__ == "__main__":
    done = sum(trial(n) for n in (5, 7, 9, 11) for _ in range(30))
    print(f"{done} random rings, all identities of Sections 2, 3 and 5.4 exact")
