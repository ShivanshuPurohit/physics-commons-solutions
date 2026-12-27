"""Zeros of the Ising partition function on the 8 by 8 torus at a real and at a complex temperature (Figure 2).

Needs numpy. Prints how well the zeros agree with the curve Re D(x, h) = 0, where D = -2h + F(x, 1/z) - F(x, z) is computed
from the droplet polynomials up to x^16, and writes the coordinates for the figure to the file given as argument.
"""
import cmath, sys
import numpy as np
from series import droplet_polynomials

P = {m: [(n, float(c)) for n, c in p.items()] for m, p in droplet_polynomials(16).items()}
L = 8


def F(x, z):
    return sum(x ** m * sum(c * z ** n for n, c in p) for m, p in P.items())


def D(x, h):
    return -2 * h + F(x, cmath.exp(2 * h)) - F(x, cmath.exp(-2 * h))


def zeros(x):
    """All 64 zeros in the field h, from the traces of the transfer matrix at 65 values of z."""
    size = 1 << L
    ones = np.array([bin(s).count('1') for s in range(size)])
    ring = np.array([bin(((s << 1) & (size - 1) | s >> (L - 1)) ^ s).count('1') for s in range(size)])
    between = x ** ones[np.bitwise_xor.outer(np.arange(size), np.arange(size))].astype(complex)
    count = L * L + 1
    values = [np.trace(np.linalg.matrix_power(between * (x ** ring * cmath.exp(2j * cmath.pi * j / count) ** ones), L)) for j in range(count)]
    return -np.log(np.roots((np.fft.fft(values) / count)[::-1])) / 2


def curve(x, t):
    """The real part of the h with Im h = t and Re D(x, h) = 0."""
    a = 0.0
    for _ in range(50):
        f = D(x, a + 1j * t).real
        a -= f * 1e-6 / (D(x, a + 1e-6 + 1j * t).real - f)
    return a


out = []
for name, x in (('real', 0.3), ('complex', 0.3 * cmath.exp(0.4j))):
    h = zeros(x)
    distance = max(abs(w.real - curve(x, w.imag)) for w in h)
    d = np.array([D(x, w) for w in h])
    k = np.round((d.imag * L * L / np.pi - 1) / 2)
    spacing = np.abs(d - 1j * np.pi * (2 * k + 1) / (L * L)).max()
    print('%-7s x = %s: |Re h| <= %.4f, distance from the curve <= %.1e, |D - i pi (2k+1)/64| <= %.1e'
          % (name, np.round(x, 4), abs(h.real).max(), distance, spacing))
    if distance > 1e-4 or spacing > 1e-4:
        sys.exit('FAIL')
    out.append('%% %s zeros\n' % name + ''.join('(%.5f,%.4f)' % (w.real, w.imag) for w in sorted(h, key=lambda w: w.imag)))
    out.append('%% %s curve\n' % name + ''.join('(%.5f,%.4f)' % (curve(x, t), t) for t in np.linspace(-np.pi / 2, np.pi / 2, 81)))
print('PASS')
if len(sys.argv) > 1:
    open(sys.argv[1], 'w').write('\n'.join(out) + '\n')
