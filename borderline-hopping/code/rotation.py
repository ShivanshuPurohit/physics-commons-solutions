"""The example in Section 6: H = exp(-A) V exp(A) on a discrete torus, where A is
the convolution with the odd kernel n_1/|n|^4. The kernel u of exp(A) should be
real with sum u^2 = 1, and |n|^3 |u(n)| should stay bounded. Near k = 0 the
symbol of A is c cos(angle between k and e_1) with |c| = pi^2, and by Fourier
inversion |n|^3 u(n) tends to explicit numbers in the two directions of the axis
e_1. The mean square of the hop H(0,x) is one third of the sum of
u(z)^2 u(z-x)^2 over z. So |x|^6 E H(0,x)^2 tends to one third of the sum of the
squares of the two numbers. The size of the eigenvectors exp(-A) delta_x should
converge as the torus grows."""
import numpy as np

c = np.pi**2
s, w = np.polynomial.legendre.leggauss(60)
s, w = (s + 1) / 2, w / 2
even = c**2 / (4 * np.pi)
odd = (c - (w * (np.sin(c * s) - c * s) / s**3).sum()) / np.pi**2
print(f"limits of |n|^3 |u(n)| in the two directions of the axis e_1: "
      f"{even + odd:.2f} and {abs(even - odd):.2f}")
print(f"limit of |x|^6 E H(0,x)^2 on the axis e_1: {((even + odd)**2 + (even - odd)**2) / 3:.1f}")

for N in (32, 64, 128, 256):
    ax = np.fft.fftfreq(N, 1 / N)
    n1, n2, n3 = np.meshgrid(ax, ax, ax, indexing="ij", sparse=True)
    r2 = n1**2 + n2**2 + n3**2
    r2[0, 0, 0] = 1
    k = n1 / r2**2
    k[N // 2] = 0                      # keeps the kernel odd on the torus
    symbol = np.fft.fftn(k)
    u = np.fft.ifftn(np.exp(symbol))
    real = np.abs(u.imag).max()
    u = u.real
    p = u[u != 0] ** 2
    size = np.exp(-(p * np.log(p)).sum())
    r = np.sqrt(r2)
    inner = np.maximum(np.maximum(abs(n1), abs(n2)), abs(n3)) < N / 4
    tops = []
    lo = 2
    while 2 * lo <= N / 4:
        shell = (r >= lo) & (r < 2 * lo) & inner
        tops.append(float((np.abs(u) * r**3)[shell].max()))
        lo *= 2
    print(f"side {N:3d}: |symbol of A| at most {np.abs(symbol).max():.4f}, "
          f"sum of u^2 = {p.sum():.12f}, size of the states {size:.4f}")
    axis = [max(abs(u[m, 0, 0]), abs(u[-m, 0, 0])) * m**3 for m in (4, 8, 16, 32, 64) if 4 * m <= N]
    print("  largest |n|^3 |u(n)| in the shells from 2, 4, 8, ...: "
          + ", ".join(f"{t:.2f}" for t in tops))
    print("  |n|^3 |u(n)| at the distances 4, 8, 16, ... on the axis: "
          + ", ".join(f"{t:.2f}" for t in axis))
    hop = np.fft.ifftn(np.abs(np.fft.fftn(u**2)) ** 2).real / 3
    print("  |x|^6 E H(0,x)^2 at the same distances: "
          + ", ".join(f"{hop[m, 0, 0] * m**6:.1f}" for m in (4, 8, 16, 32, 64) if 4 * m <= N))
    assert real < 1e-12 and abs(p.sum() - 1) < 1e-10
