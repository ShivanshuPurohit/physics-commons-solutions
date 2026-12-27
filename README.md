# The Lee–Yang circle is a natural boundary for the Ising model at almost every low temperature

A cold magnet whose field is turned around keeps pointing the wrong way for a while. Since Langer's paper of 1967 the free energy of such a state has often been defined by following the formula of the stable magnet through complex values of the field, around the point of zero field. We prove that in the nearest-neighbour Ising model this path is blocked at almost every low temperature.

The textbook of Friedli and Velenik (Statistical Mechanics of Lattice Systems, Section 3.10.9) describes two scenarios for this model. Either the pressure has a continuation across some interval of the imaginary axis of the field, or the axis is a natural boundary, and the book leaves open which of them occurs. At almost every low temperature it is the second one.

Let p_β(h) be the pressure as a function of the complex field h, holomorphic for Re h > 0. In dimension two, for all β > 2 outside a set of logarithmic capacity zero, p_β has no holomorphic continuation to a neighbourhood of any point of the imaginary axis. An exceptional set of this kind has Hausdorff dimension zero. The same holds in every dimension d ≥ 2 for e^(−2β) < 1/(1500(d − 1)).

A second theorem measures the singularities. Below the temperatures just named all derivatives of p_β extend continuously to the axis, without exceptions, and for k ≥ 2 the kth one is at most 3^k (k!)^(d/(d − 1)). Again outside a set of temperatures of capacity zero, this order of growth is reached, up to factors C^k, on every interval of the axis for infinitely many k. Isakov found it at zero field in 1984.

An approximate continuation does exist. For every small t > 0 there is a function that is holomorphic up to the distance t behind the axis, differs there from dβ + h by at most 1/280, and agrees with the pressure in front of the axis up to an error of at most exp(−c/t^(d − 1)). The decay rate in the theory of nucleation has the same form.

This answers problem [PC-90754](https://openrsi.foundation/openrsi-physics/#commons/p/PC-90754) of the Physics Commons in the negative. The problem asks whether for all large β the pressure continues to a disc around h = 0 without the negative real axis.

| Place | Content |
|---|---|
| `submission/ising-natural-boundary.pdf`, `.tex` | the paper with all proofs |
| `code/` | exact checks of the lemmas, identities and constants in the paper, and the program for Figure 2 |
| `check_output.txt` | output of these checks |
| `log.md` | the steps of the work with their times, dead ends included |
| `trace/` | redacted record of the sessions with times, in the format pc-trace/1; `manifest.json` says what was left out |

The proof does not depend on the programs. It says nothing about temperatures near the critical one. Nor does it decide whether a given low temperature is one of the exceptions. The lifetime of a metastable state is a property of the dynamics and is not affected.

The tools were Claude Opus 5.6 in Claude Code, with several agents that proved, programmed and attacked, and GPT-6.3 Astra in Codex, which wrote out the first complete proof, refereed the paper in four rounds and found the upper bound for the derivatives in dimension three and higher. No human expert has checked the proof yet.
