"""The numbers in the proof of Lemma 4.2 and a small exhaustive example."""
import itertools
from math import comb, lgamma, log, log2

import numpy as np

# A number zeta is rounded to an integer of modulus at most 4 zeta^2.
z = np.linspace(-6, 6, 240001)
z = z[abs(abs(z) - .5) > 1e-9]
assert (abs(np.rint(z)) <= 4 * z ** 2).all()

# Hamming balls of radius n/8 have fewer than 2^(3n/4) elements.
assert all(sum(comb(n, i) for i in range(n // 8 + 1)) < 2 ** (.75 * n) for n in range(8, 1200))
h = -(log2(1 / 8) / 8 + 7 / 8 * log2(7 / 8))
print(f"binary entropy of 1/8 is {h:.4f}")

# Integer lists of length G with sum |m| <= l: at most 2^l binom(G + l, l).
for size in range(1, 5):
    for l in range(0, 6):
        lists = sum(sum(map(abs, m)) <= l for m in itertools.product(range(-l, l + 1), repeat=size))
        assert lists <= 2 ** l * comb(size + l, l)



def log2_binom(a, b):
    return (lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1)) / log(2)


# How large alpha must be for 2^l binom(C4 n + l, l) <= 2^(n/8), l = 8 C^2 C4 n / alpha^2.
for c4 in (10, 100, 1000):
    alpha = 1.
    while any((l := int(8 * c4 * n / alpha ** 2)) + log2_binom(c4 * n + l, l) > n / 8
              for n in (100, 1000, 10 ** 4, 10 ** 5)):
        alpha *= 1.1
    print(f"C_4 = {c4:<5d} C = 1: alpha = {alpha:.0f} is enough")

# All 2^n choices of signs for n sites of a line. The best pair that differs in
# more than n/8 places against a typical random pair, in units of sqrt(n).
rng = np.random.default_rng(90744)
theta = np.linspace(0, np.pi, 401)
print("sites n   best pair   median pair   (largest value of |F' - F| / sqrt(n))")
for n in (6, 8, 10, 12):
    x = np.arange(n, 2 * n)
    wave = 2 * np.cos(np.outer(theta, x))
    # F' - F = 2 sum_S (+-) cos: only the pattern of changed signs matters.
    patterns = np.array(list(itertools.product((-1, 0, 1), repeat=n)), dtype=np.int8)
    patterns = patterns[abs(patterns).sum(1) > n / 8]
    sup = np.concatenate([abs(2 * wave @ part.T).max(0)
                          for part in np.array_split(patterns, 1 + len(patterns) // 20000)])
    pairs = rng.integers(0, 2, (4000, n)) - rng.integers(0, 2, (4000, n))
    typical = abs(2 * wave @ pairs.T).max(0)
    print(f"{n:5d}   {sup.min() / n ** .5:9.2f}   {np.median(typical) / n ** .5:11.2f}")
