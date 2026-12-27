# Formal proof

The files in `Osc/` derive Fourier's law from Hamilton's equations for the one-dimensional crystal, once with a single clock and once with a clock on every bond. They compile without `sorry`, and the main theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`, which every Mathlib proof may use.

## What is proved

A motion is a continuous curve that satisfies Hamilton's equations of the given Hamiltonian except at countably many times. All partial derivatives that occur are required to exist at the other times (`HamiltonAt` in `Defs.lean`). The initial state is random and nothing else is. A single clock starts at the angle zero, and its pulses have the same shape in both slots. Local clocks may start at any angles for which no contact is in progress at the time zero (`Admissible` in `LDefs.lean`), for instance all in the second half of their turn. On a long ring most random choices of the angles violate this condition. The paper treats them too, the files do not.

| Theorem | File | Content |
|---|---|---|
| `exists_isFlow` | `Main` | one clock: there is a motion from almost every initial state |
| `motion_eq_run` | `Ring` | every motion follows the contact rule |
| `hamiltonian_heatEquation` | `Main` | for every classical solution T of the heat equation and every continuous f, the energy profile converges in mean square to T, uniformly up to a fixed macroscopic time |
| `theorem2_full` | `PaperStatements` | local equilibrium at the ends of the slots: the phases are uniform and independent of the energies, and the energies equal, up to a mean square error C/ℓ per atom, those of a Gibbs state with the local temperature T |
| `hamiltonian_correlation` | `Main` | exact variance and covariances of the energies that pass in two slots |
| `hamiltonian_greenKubo` | `Main` | the sum of the correlations and the limit of the mean square both give the constant of the heat equation, for every length of the ring |
| `conductivity` | `Main` | this constant is 1/6 for the simplest rule and positive for every admissible one |
| `exists_isFlowL`, `motion_follows` | `LMain`, `PaperStatements` | the same two facts when every bond has its own clock. `motion_eq_runL` in `LUnique` gives the actions and the energy that has passed |
| `local_heatEquation` | `LMain` | heat equation with local clocks at every real time, with one L₀ for all admissible clock angles |
| `local_greenKubo` | `LMain` | mean square of the energy that has passed in K periods with local clocks, error C/√K, uniform in the admissible angles and in the length L ≥ 3 |
| `reservoirs_rot` | `ReservoirsFrame` | mean current between two harmonic reservoirs. This one starts from the contact rule and the exchange of states in the outer parts and not from Hamilton's equations |
| `H_eq_paper`, `HL_eq_paper` | `PaperH` | the two Hamiltonians are the formulas (1.3) and (1.6) of the paper, typed again in the units of the paper |
| `crystal_not_vacuous`, `local_not_vacuous` | `Examples` | the hypotheses can be met: the main theorems applied to a solution of the heat equation that is not constant |

Most definitions are in `Defs.lean`, `Defs2.lean` and `LDefs.lean`. The others are `IsFlow`, `energy`, `passed` and `simplest` in `Main.lean`, `IsFlowL` and `passedEnergy` in `LMain.lean`, `Regular` in `Basic.lean`, `leadRunRot` in `ReservoirsFrame.lean`, `Follows` in `LUnique.lean` and `Tw` in `Examples.lean`. The hypothesis `PulseUnique` of `motion_eq_run` and `motion_eq_runL` is stated in `PulseDefs.lean` and proved as `pulseUnique` in `Pulse.lean`. A reader who wants to know what has been proved needs these definitions, `PaperH.lean`, and the statements of the theorems in the table.

## What is not

Dimensions above one, the stationary state between reservoirs (only its mean current is here), local equilibrium with local clocks, the correlations of the current with local clocks, the statements on conserved quantities and mixing, and the rate of convergence in the heat equation are proved in the paper but not in these files.

## Units and words

Boltzmann's constant and the lattice constant are 1. With one clock a slot lasts one unit of time, the ring has 2ℓ atoms, and what the paper calls a round is called a turn in the comments. With local clocks the unit of time is the period of a clock, which is two slots, so the heat equation there has the constant 2D. The heat capacity per atom is 1. So the conductivity is D when time is measured in slots and 2D when it is measured in periods of the local clocks. In physical units both are k_B aD/τ. In the comments (V), (H), (contact), (window) and (Hloc) are the formulas (1.2) to (1.6) of the paper.

## How to check

With Lean's package manager:

```bash
lake exe cache get && lake build
```

`lakefile.toml` pins the Mathlib commit and `lean-toolchain` the version of Lean. We compiled the files with `lean` against a compiled copy of Mathlib of this commit, without `lake`. If you have such a copy, this does the same in about three minutes and ends with the list of axioms:

```bash
MATHLIB=/path/to/mathlib4 ./check.sh
```
