# Simulations and checks

None of these programs is part of a proof. They test the formulas of the paper against direct computation. C programs need a C compiler, `hamiltonian/` a C++17 compiler, and the Python files need Python 3. `identities/check.py` also needs NumPy.

`./table.sh > new_table.txt` produces every number of Table 1 and the numbers on pulses of the wrong length, in about five minutes on ten cores. Our output is in `table.txt`. Each result of `osc` and `local_clocks` also contains the exact value for the size of the crystal in question. Among the 19 comparisons the largest deviation is 2.4 standard errors, in the run with N = 3, b = 0.7 and L = 64, which gave 0.2485 ± 0.0005 where 0.2497 is exact. A repetition with 56 times as many crystals gave 0.24980 ± 0.00006 (`second_row.txt`). All 27 runs of this row, with the twelve of seeds 101 to 106 and 131 to 136, give 0.24972 ± 0.00006 together, and 0.24969 is exact.

| File | What it does |
|---|---|
| `osc.c` | crystal with one clock, any dimension: mean square of the current, decay of a cosine profile, local equilibrium, current between two reservoirs |
| `second_row.sh`, `second_row.txt` | the second row of Table 1 repeated with 56 times as many crystals, and its output |
| `local_clocks.c` | the same in one dimension with a clock on every bond. In a profile run an eighth argument 1 sorts the clock angles. A ninth argument 1 selects the crystal with three arcs |
| `perturb.c` | the simplest rule with pulses that are too long or too short |
| `backward.c` | the crystal run backwards in time from a local Gibbs state. The number in Section 12 of the paper comes from `backward 4 128 800 20000 2 0.9` |
| `flow.py` | exact fractions: both pulses against the contact rule for N = 2, 3, 4, 5, 7, jumps of the phases, constants of the proof of local equilibrium |
| `hamiltonian/run.sh` | integrates Hamilton's equations of whole crystals, clocks included, with smooth pulses and automatic derivatives, and compares every contact with the rule |
| `hamiltonian/exact_pair.py` | integrates one pair in exact fractions, 10,471 cases |
| `identities/newform.py` | exact fractions: change of the phases, martingale of the Green–Kubo proof, ages |
| `identities/family.py` | cos πX cos πY in the place of the squares gives the same rule |
| `identities/check.py` | mean energies and mean square of the current for random, rising, falling, alternating and tent-shaped clock angles |

The calls are `osc seed mode d L turns samples N b arcs [T₊ T₋]`, `local_clocks seed mode L periods samples N b [sorted] [arcs]` and `perturb seed L turns samples d1 d2`. Mode 1 is the mean square of the current, 3 the cosine profile and 4 the current between two reservoirs. In the comments (V), (H), (contact), (window) and (Hloc) are the formulas (1.2) to (1.6) of the paper.

In `osc.c` and `local_clocks.c` a phase is a 64-bit number to which fresh random bits are appended when a contact shifts the used ones out. This is the same as drawing the initial phase with as many digits as the run needs.
