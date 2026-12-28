"""Sections 5.3, 5.5 and 5.6 on finite boxes, where all boundary values are
explicit. Checks (5.3), (5.4), the three cases and the comparison in the proof
of (5.11) at random points, and (5.8), (5.10) by simulating the random steps."""
import numpy as np

rng = np.random.default_rng(90744)
SIGMA = .75


def angle(z, a, b):
    """P_z((a, b)): the angle under which (a, b) is seen from z, over pi."""
    return (np.arctan((b - z.real) / z.imag) - np.arctan((a - z.real) / z.imag)) / np.pi


class Site:
    """C_y and A_y for one site of a finite matrix."""

    def __init__(self, h, y):
        rest = np.delete(np.arange(len(h)), y)
        self.e, vec = np.linalg.eigh(h[np.ix_(rest, rest)])
        self.w = (h[rest, y] @ vec) ** 2
        self.h, self.y = h, y

    def c(self, z):
        return z + (self.w / (self.e - z)).sum()

    def a(self, z):
        return 1 + (self.w / abs(self.e - z) ** 2).sum()

    def level(self, s):
        """All real E with C_y(E) = s."""
        g = self.h.copy()
        g[self.y, self.y] = s
        return np.linalg.eigvalsh(g)

    def bands(self):
        """The set {|C_y| <= SIGMA} as intervals; C_y increases between poles."""
        return np.column_stack([self.level(-SIGMA), self.level(SIGMA)])


def meet(p, q):
    out = [(max(a, c), min(b, d)) for a, b in p for c, d in q if max(a, c) < min(b, d)]
    return np.array(out).reshape(-1, 2)


def model(side, lam):
    pts = np.array([(i, j, k) for i in range(side) for j in range(side)
                    for k in range(side)], float)
    d = pts[:, None] - pts[None]
    r2 = (d ** 2).sum(-1)
    np.fill_diagonal(r2, 1.)
    hop = (r2 - 3 * d[..., 2] ** 2) / r2 ** 2.5
    np.fill_diagonal(hop, 0.)
    h = lam * hop + np.diag(rng.uniform(-1, 1, len(hop)))
    o, x = rng.choice(len(h), 2, replace=False)
    return h, o, x


def check_points():
    worst = {"triangle": 0., "A": 0., "comparison": -np.inf, "u >= v": -np.inf, "sum": -np.inf}
    n = outside = 0
    for side, lam in ((2, .3), (3, .1), (3, .5), (4, .2)):
        for _ in range(25):
            h, o, x = model(side, lam)
            sites = [Site(h, o), Site(h, x)]
            window = np.array([[-.6, .5]])
            allowed = meet(meet(sites[0].bands(), sites[1].bands()), window)
            if not len(allowed):
                continue
            for _ in range(40):
                z = complex(rng.uniform(-1.5, 1.5), 10 ** rng.uniform(-6, .5))
                v = angle(z, allowed[:, 0], allowed[:, 1]).sum()
                p_window = angle(z, *window[0])
                us = []
                for s in sites:
                    c = s.c(z)
                    worst["A"] = max(worst["A"], abs(s.a(z) * z.imag / c.imag - 1))
                    u = angle(c, -SIGMA, SIGMA)
                    bands = s.bands()
                    assert abs(u - angle(z, bands[:, 0], bands[:, 1]).sum()) < 1e-6
                    area = abs(c - SIGMA) * abs(c + SIGMA) * np.sin(np.pi * u)
                    worst["triangle"] = max(worst["triangle"], abs(area / (2 * SIGMA * c.imag) - 1))
                    worst["u >= v"] = max(worst["u >= v"], v - u)
                    us.append(u)
                worst["sum"] = max(worst["sum"], p_window - v - (2 - sum(us)))
                if not 1e-6 < v <= 1 / (8 * np.pi):
                    continue
                n += 1
                # one of the three cases
                assert v <= p_window <= .5 or any(v <= u <= .8 for u in us)
                # comparison of A_y(Z) with its values on the real axis
                far = 4 / (np.pi * v)
                for s in sites:
                    mean = 0.
                    for a, b in allowed:
                        t = np.linspace(0, 1, 402)[1:-1]
                        lo, hi = np.arctan2(np.array([a, b]) - z.real, z.imag)
                        e = z.real + z.imag * np.tan(lo + (hi - lo) * t)
                        mean += (hi - lo) / np.pi * np.mean([np.log(s.a(y)) for y in e])
                    gap = np.log(s.a(z)) - np.log(2 * far ** 2) - 2 / v * mean
                    worst["comparison"] = max(worst["comparison"], gap)
    print(f"(5.3) and (5.4) hold up to {worst['A']:.1e} and {worst['triangle']:.1e}")
    print(f"v_x - u_y at most {worst['u >= v']:.1e}, P(I) - v_x - (2 - u_0 - u_x) at most {worst['sum']:.1e}")
    print(f"{n} exit points: always one of the three cases;")
    print(f"log A_y(Z) minus its bound at most {worst['comparison']:.2f} (must be <= 0)")
    assert worst["A"] < 1e-6 and worst["triangle"] < 1e-6 and n > 100
    assert max(worst["comparison"], worst["u >= v"] - 1e-9, worst["sum"] - 1e-9) <= 0


def distance_to_exit(z, bands, theta):
    """A radius r such that v > theta on the disc of radius r around z.
    By Harnack's inequality v(w) >= v(z) (y - r)/(y + r) for |w - z| <= r."""
    v = angle(z, bands[:, 0], bands[:, 1]).sum()
    q = theta / v
    return z.imag * (1 - q) / (1 + q), v


def check_walk():
    print("\nRandom steps from z_0 = 2i, theta = v(z_0)/2, 4000 paths each")
    print("P(Y=0) and its exact value (v(z_0) - theta)/(1 - theta), which is at least theta by (5.8),")
    print("the weight of I_x under the law of E', which is v(z_0), and the two sides of (5.10)")
    print("  theta    P(Y=0)            exact    law of E' in I_x   v(z_0)   log|G(z_0)|   mean log|G(Z)|")
    for side, lam in ((2, .5), (2, .8), (3, .3)):
        while True:
            h, o, x = model(side, lam)
            s0, sx = Site(h, o), Site(h, x)
            bands = meet(s0.bands(), sx.bands())
            if len(bands):
                break
        val, vec = np.linalg.eigh(h)
        weight = vec[o] * vec[x]
        z0 = 2j
        v0 = angle(z0, bands[:, 0], bands[:, 1]).sum()
        theta = v0 / 2
        paths, real, inside, logs = 4000, 0, 0., []
        for _ in range(paths):
            z = z0
            while True:
                r, v = distance_to_exit(z, bands, theta)
                if z.imag < 1e-9 or v - theta < 1e-4 * theta:
                    break
                z += r * np.exp(2j * np.pi * rng.random())
            on_axis = z.imag < 1e-9
            real += on_axis
            inside += v
            logs.append(np.log(abs((weight / (val - z)).sum())))
        start = np.log(abs((weight / (val - z0)).sum()))
        p, exact = real / paths, (v0 - theta) / (1 - theta)
        error = np.sqrt(exact * (1 - exact) / paths)
        mean, spread = np.mean(logs), np.std(logs) / np.sqrt(paths)
        print(f"  {theta:.4f}   {p:.4f} +- {error:.4f}  {exact:.4f}   {inside / paths:.4f}"
              f"             {v0:.4f}   {start:8.3f}      {mean:8.3f} +- {spread:.3f}")
        assert exact >= theta and abs(p - exact) < 4 * error
        assert abs(inside / paths - v0) < 4 * error and start < mean + 4 * spread


if __name__ == "__main__":
    check_points()
    check_walk()
