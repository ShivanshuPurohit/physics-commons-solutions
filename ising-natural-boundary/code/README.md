# Programs

Run them in this folder with Python 3.10 or newer. Only `figure.py` needs more than the standard library, namely numpy. Every program returns a nonzero status if a check fails. The first three print PASS or FAIL for every item and use six processes. The times were measured on an Apple M4 Max.

- `geometry.py` tests the lemmas about single islands and pairs of islands on all islands in small boxes and on random ones in dimensions 2 to 4 (28 s).
- `identities.py` tests the sums over islands for Z_+ and Z_-, term by term modulo a prime, for 15 sets W and two sets for which they must fail (32 s).
- `counting.py` counts islands in dimensions 2 and 3, computes the droplet polynomials up to x^40 and checks the constants with rational bounds (16 s).
- `series.py` computes the droplet polynomials up to x^16 that `figure.py` uses, by a second method, and compares them at z = 1 with Onsager's solution (0.1 s).
- `strength.py` tests Lemma 8.1 in dimension 2 up to x^12 in exact arithmetic (0.1 s).
- `figure.py` computes the zeros on the 8 by 8 torus for Figure 2 and their distance from the predicted curve.
