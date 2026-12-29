"""Illustration of Theorem 1.1 on rings of n sites, d = 1. The solution psi with
psi(0) = 1 and (H - E) psi = 0 off the site 0 stays bounded in norm as n grows
if site 0 is solvable in the infinite system. Not a proof of anything."""
import numpy as np

rng = np.random.default_rng(90744)
SIZES = (64, 128, 256, 512, 1024)
SAMPLES = 160
WIDTH, E = 8., .3


def norm2(n, decay, random_signs):
    r = np.arange(1, n // 2 + 1)
    k = np.r_[0., r ** -decay]
    if random_signs:
        k[1:] *= rng.choice((-1., 1.), n // 2)
    i = np.arange(n)
    dist = abs(i[:, None] - i)
    h = k[np.minimum(dist, n - dist)]
    h[i, i] = rng.uniform(-WIDTH / 2, WIDTH / 2, n) - E
    u = np.linalg.solve(h[1:, 1:], -h[1:, 0])
    return 1 + u @ u


def main():
    print(f"Median of |psi|^2, site energies uniform on [-4, 4], E = {E}, {SAMPLES} samples")
    print("sites                    " + "".join(f"{n:>8d}" for n in SIZES))
    for name, decay, signs in (("random signs, 1/|n|", 1., True),
                               ("random signs, 1/|n|^1.5", 1.5, True),
                               ("one sign, 1/|n|", 1., False)):
        row = [np.median([norm2(n, decay, signs) for _ in range(SAMPLES)]) for n in SIZES]
        print(f"{name:<25s}" + "".join(f"{v:8.1f}" for v in row))


if __name__ == "__main__":
    main()
