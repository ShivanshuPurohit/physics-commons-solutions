"""Averages over one site energy: (3.2), Lemma 5.5 and Lemma 5.6 on finite boxes
with the dipole kernel. V_x is uniform on [-1, 1]."""
import numpy as np

rng = np.random.default_rng(90744)


def box(side, lam):
    pts = np.array([(i, j, k) for i in range(side) for j in range(side)
                    for k in range(side)], float)
    d = pts[:, None] - pts[None]
    r2 = (d ** 2).sum(-1)
    np.fill_diagonal(r2, 1.)
    kernel = (r2 - 3 * d[..., 2] ** 2) / r2 ** 2.5
    np.fill_diagonal(kernel, 0.)
    return lam * kernel


def boundary(h, e, sites):
    rest = np.delete(np.arange(len(h)), sites)
    u = np.eye(len(h))[:, sites]
    a = h[np.ix_(rest, rest)] - e * np.eye(len(rest))
    u[rest] = np.linalg.solve(a, -h[np.ix_(rest, sites)])
    return u, (h @ u - e * u)[sites]


def mean_share(n0, cross, nx, centre, scale):
    """Mean over v uniform on [-1,1] of scale^2 / |(v-centre) f0 - scale fx|^2
    with |f0|^2 = n0, f0.fx = cross, |fx|^2 = nx. Closed form."""
    shift = scale * cross / n0
    disc = np.sqrt(max(n0 * nx - cross ** 2, 0.)) * abs(scale) / n0
    angle = np.arctan((1 - centre - shift) / disc) - np.arctan((-1 - centre - shift) / disc)
    return scale ** 2 / (2 * n0 * disc) * angle


def main():
    worst32 = worst56 = np.inf
    worst_q = 0.
    n32 = n56 = 0
    sigma = .75
    for side, lam in ((3, .05), (3, .4), (4, .1), (4, 1.), (5, .3)):
        hop = box(side, lam)
        n = len(hop)
        for _ in range(60):
            pot = rng.uniform(-1, 1, n)
            h = hop + np.diag(pot)
            e = rng.uniform(-1.2, 1.2)
            o, x = rng.choice(n, 2, replace=False)
            two, m = boundary(h, e, [o, x])
            b, dx = m[1, 0], pot[x] - m[1, 1]
            px, mx = boundary(h, e, [x])
            cx = pot[x] - mx[0, 0]
            rho = px[o, 0]
            n0, nx, cross = two[:, 0] @ two[:, 0], two[:, 1] @ two[:, 1], two[:, 0] @ two[:, 1]
            mean = mean_share(n0, cross, nx, dx, b)
            # (3.2): gamma = 1 and h_0 = 1 - |c_x| for the uniform law.
            if abs(cx) < 1 and abs(rho) <= 1:
                big = max(1., n0 / 2, nx / 2)
                bound = min(abs(b), 1 - abs(cx)) / (20 * big)
                worst32 = min(worst32, mean / bound)
                n32 += 1
            # Lemma 5.6(a): solution u of (H^x - E) u = delta_o.
            if abs(cx) <= sigma:
                rest = np.delete(np.arange(n), x)
                rhs = (rest == o).astype(float)
                u = np.linalg.solve(h[np.ix_(rest, rest)] - e * np.eye(n - 1), rhs)
                ax, nu = px[:, 0] @ px[:, 0], np.linalg.norm(u)
                dd = min(1 / ax, abs(rho) / (nu * np.sqrt(ax)))
                worst56 = min(worst56, mean / (.25 * (1 - sigma) * dd))
                n56 += 1
                # Lemma 5.6(b).
                p0, m0 = boundary(h, e, [o])
                c0 = pot[o] - m0[0, 0]
                if abs(c0) <= sigma:
                    green = np.linalg.solve(h - e * np.eye(n), np.eye(n)[:, o])[x]
                    q = 2 * np.linalg.norm(p0) * ax ** 1.5 / abs((pot[o] - c0) * (pot[x] - cx))
                    worst_q = max(worst_q, abs(green) / (dd * q))
    print(f"(3.2): mean share over bound at least {worst32:.2f} in {n32} cases (must be >= 1)")
    print(f"Lemma 5.6(a): mean share over bound at least {worst56:.2f} in {n56} cases (must be >= 1)")
    print(f"Lemma 5.6(b): |G| / (D Q) at most {worst_q:.3f} (must be <= 1)")
    assert worst32 >= 1 and worst56 >= 1 and worst_q <= 1

    # Lemma 5.5 on a box: weights of the atoms, length of {|C_0| <= s}, averaging.
    hop = box(4, .5)
    n = len(hop)
    pot = rng.uniform(-1, 1, n)
    err = 0.
    for v in rng.uniform(-1, 1, 5):
        pot[0] = v
        val, vec = np.linalg.eigh(hop + np.diag(pot))
        rest = np.arange(1, n)
        sub = hop[1:, 1:] + np.diag(pot[1:])
        for k in rng.choice(n, 8, replace=False):
            u = np.linalg.solve(sub - val[k] * np.eye(n - 1), -hop[1:, 0])
            err = max(err, abs(vec[0, k] ** 2 * (1 + u @ u) - 1))
    print(f"Lemma 5.5: nu({{e}}) A_0(e) = 1 up to {err:.1e}")
    assert err < 1e-6
    ends = []
    for s in (-.6, .6):
        pot[0] = s
        ends.append(np.linalg.eigvalsh(hop + np.diag(pot)))
    length = (ends[1] - ends[0]).sum()
    print(f"(5.5): the set |C_0(E)| <= 0.6 has length {length:.12f} (2 * 0.6 expected)")
    assert abs(length - 1.2) < 1e-10


if __name__ == "__main__":
    main()
