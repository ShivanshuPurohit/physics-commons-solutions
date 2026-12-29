"""Lemmas 5.2 to 5.4 on periodic boxes: the norm of the dipole hopping, the decay
of G_z(0, x) at complex energies and its first-order term at z = i eta."""
import numpy as np

rng = np.random.default_rng(90744)


def setup(side):
    c = np.fft.fftfreq(side, 1 / side)
    n1, n2, n3 = np.meshgrid(c, c, c, indexing="ij")
    r2 = n1 ** 2 + n2 ** 2 + n3 ** 2
    r2[0, 0, 0] = 1.
    k = (r2 - 3 * n3 ** 2) / r2 ** 2.5
    k[0, 0, 0] = 0.
    # The planes n_i = -side/2 have no mirror image; leave them out.
    for axis in range(3):
        index = [slice(None)] * 3
        index[axis] = side // 2
        k[tuple(index)] = 0.
    r = np.sqrt(r2)
    r[0, 0, 0] = 0.
    return k, np.fft.fftn(k).real, r


def green(pot, lam, symbol, z):
    """Column G_z(., 0) by conjugate gradients for (H - E)^2 + h^2."""
    e, h = z.real, z.imag

    def shifted(u):
        return (pot - e) * u + lam * np.fft.ifftn(symbol * np.fft.fftn(u)).real

    f = np.zeros_like(pot)
    f[0, 0, 0] = 1.
    w, r = np.zeros_like(pot), f.copy()
    p, rho = r.copy(), 1.
    for _ in range(4000):
        q = shifted(shifted(p)) + h * h * p
        a = rho / (p * q).sum()
        w += a * p
        r -= a * q
        new = (r * r).sum()
        if new < 1e-24:
            break
        p, rho = r + new / rho * p, new
    return shifted(w) + 1j * h * w


def main():
    for side in (16, 32, 64):
        symbol = setup(side)[1]
        print(f"side {side}: symbol of T between {symbol.min():.3f} and {symbol.max():.3f}")
    side = 32
    k, symbol, r = setup(side)
    norm = abs(symbol).max()
    shells = [(1, 2), (2, 4), (4, 8), (8, 15.5)]
    masks = [(r >= a) & (r < b) for a, b in shells]

    print("\nMean of |x|^3 |G_z(0,x)| over shells, lambda = 0.1, z = 0.3 + ih")
    print("   h   " + "".join(f"  {a:g}<=|x|<{b:g}".ljust(15) for a, b in shells))
    for h in (1., .5, .25, .125):
        total = np.zeros(len(shells))
        for _ in range(8):
            g = green(rng.uniform(-1, 1, (side,) * 3), .1, symbol, .3 + 1j * h)
            total += [(r ** 3 * abs(g))[m].mean() / 8 for m in masks]
        print(f"{h:6.3f} " + "".join(f"  {t:<13.4f}" for t in total))

    print("\nLemma 5.4(b) at eta = 4 |T| lambda: largest shell mean of")
    print("|x|^3 |G(0,x) + lambda K g_0 g_x| divided by lambda^2 / eta^3")
    for lam in (.01, .1, 1., 10.):
        eta = 4 * norm * lam
        total = np.zeros(len(shells))
        for _ in range(8):
            pot = rng.uniform(-1, 1, (side,) * 3)
            g = green(pot, lam, symbol, 1j * eta)
            first = 1 / (pot - 1j * eta)
            rest = g + lam * k * first * first[0, 0, 0]
            total += [(r ** 3 * abs(rest))[m].mean() / 8 for m in masks]
        print(f"lambda = {lam:<5g} eta = {eta:<8.3f} {total.max() * eta ** 3 / lam ** 2:.2f}")


if __name__ == "__main__":
    main()
