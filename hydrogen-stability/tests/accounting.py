"""Cross-check the paper and Lean tables with the logs using exact fractions."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Run with Python assertions enabled")


def rows(path):
    pairs = re.findall(r"^\s*\[\s*([\d,\s]+?)\s*\],\s*--\s+([ab]\d+)\s*$",
                       Path(path).read_text(), re.M)
    assert len(pairs) == len(set(name for _, name in pairs)) == 13, path
    return {name: tuple(map(int, values.split(","))) for values, name in pairs}


paper = Path("verification.tex").read_text()
table = {}
for line in paper.splitlines():
    if re.match(r"^[ab]\d+\s*&\s*\d+\s*&", line):
        key, *prices = line.strip().rstrip("\\").split(" & ")
        assert key not in table and len(prices) == 8
        table[key] = tuple(map(int, prices))
for path in ["verify/Assembly.lean", "evidence/clang.log", "evidence/ftlc.log",
             "evidence/gcc.log", "evidence/mpfr.log"]:
    assert rows(path) == table, path

grids = re.findall(r"([ab]\d)\s*&\s*(\.\d+)\s*&\s*(\.\d+)\s*&\s*(\d+)", paper)
cpp = re.findall(r'\{"([ab]\d)",(\.\d+),(\.\d+),(\d+)\}', Path("verify/trials.hpp").read_text())
assert grids == cpp and len(grids) == 13

best = {}
for name, (m, q, cap, finite, infinite, electron, average, pair) in table.items():
    data = Path("verify/profiles", name + ".txt").read_text().split()
    assert len(data) == 139 and [m, q] == list(map(int, data[:2]))
    K, M = (F(float(value)) for value in data[7:9])
    assert cap == min(14, 1 + (2 * K * M) // 1)
    for n in range(2, m + 1):
        same = comb(n // 2, 2) + comb((n + 1) // 2, 2)
        for p in range(1 if n == 2 else 2, min(q, cap - n) + 1):
            cost = (p - 1) * finite + infinite + n * electron + average + same * pair
            price = F(cost, (n + p - 1) * 10**6)
            best[n, p] = min(price, best.get((n, p), price))

expected = {(2, 1)} | {(n, N - n) for N in range(4, 15) for n in range(2, N - 1)}
assert set(best) == expected and len(best) == 67
central = {(n, N - n) for N in range(6, 13) for n in range(2, N - 2)}
assert len(central) == 35 and max(best[k] for k in central) == best[4, 4] == F(345661, 700000)
assert max(best.values()) == best[6, 7] == F(2962919, 6000000) < F(247, 500)
atom = F(183615, 367430)
assert F(1841, 4000) * F(15, 14) == F(493125, 10**6)
assert F(92101, 100000) * F(15, 14) * atom < F(49313, 100000) < F(247, 500)
assert F(247, 500) < F(99, 100) * atom
print("13 matching rows. Maximum for 67 pairs", best[6, 7], "at (6, 7).")
print("Maximum for the 35 intermediate pairs", best[4, 4], "at (4, 4).")
