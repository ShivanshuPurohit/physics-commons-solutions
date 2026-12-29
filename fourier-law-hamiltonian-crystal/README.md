# Fourier's law for an exactly solvable Hamiltonian crystal

A crystal of harmonic oscillators whose neighbours exchange energy through an explicit pair energy conducts heat by Fourier's law, and its conductivity can be computed exactly. The Hamiltonian does not depend on time, only the initial state is random, and no parameter changes with the size of the crystal.

When two neighbouring atoms meet, the one whose vibration is ahead doubles its lead and gives half of its energy to the other one. A continuous pair energy that is not quadratic has this effect in one contact. The digits of the phase differences then act like the random numbers of a solvable stochastic model, although every one of them is contained in the initial state.

In dimension d the conductivity is κ = k_B/(6d a^(d−2) τ), where a is the lattice constant and τ the time from one meeting of an atom to the next. In one dimension every bond can have its own clock. Between two reservoirs the stationary state of L atoms then passes the mean energy k_B(T₊ − T₋)/(3L − 2) in every period of the clocks. In the variant with three arcs an atom that is ahead by less than a third of a turn triples its lead and gives two thirds of its energy to the other one, and otherwise each gives a third of its energy to the other. There the energy per period is k_B(T₊ − T₋)/(2L − 1), and this is the chain for problem PC-3837 of the Physics Commons. The crystal with one clock answers problem PC-1134.

The interaction is made to measure. The atoms have equal frequencies, a clock tells them when to meet, and the pair energy is chosen such that a contact acts as a baker's map. We do not claim that generic crystals behave like this.

| Place | Content |
|---|---|
| `submission/fourier.pdf`, `submission/fourier.tex` | the paper with all proofs |
| `lean/` | formal proof of large parts of the one-dimensional results, from Hamilton's equations to the heat equation and the conductivity. Its README says what is proved and what is not |
| `code/` | integration of Hamilton's equations, exact tests of the identities, simulations for Table 1 |
| `check_output.txt` | output of the Lean build and of the tests. The long simulations are in `code/table.txt` and `code/second_row.txt` |
| `log.md` | the steps of the work with their times, dead ends included |

The sources are in the bibliography of the paper. The checks are run with `lean/check.sh`, `code/table.sh` and `code/hamiltonian/run.sh`, and the README files in `lean/` and `code/` say what they need.

The tools were Claude Opus 5.6 in Claude Code, with several agents that proved, programmed and attacked, and GPT-6 Astra in Codex as an independent auditor.
