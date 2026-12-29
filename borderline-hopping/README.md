# Almost every hopping kernel at the borderline decay excludes localization

Disorder can trap a quantum particle. P. W. Anderson found this in 1958, and for a particle that hops on a crystal it is a theorem in d dimensions if the disorder is strong, its law is sufficiently regular, and the amplitude of a hop over the distance R falls like 1/R^r with a power r > d. At r = d a count of resonances suggests that the trapping fails. Excitations that hop between dipoles in three dimensions sit on this border, and physicists expect that they are not trapped. The paper in this folder treats the border.

The operator is H = V + K∗ on the lattice Z^d. The site energies V_x are independent with a common law that has a density, and K(n) = K(−n) is the amplitude of a hop by n, the same everywhere in the lattice. No eigenvalue means that no state is trapped.

Let K be random, with one number K(n) = K(−n) for each pair {n, −n}, drawn once for the whole lattice and independently of the other pairs and of the site energies. Suppose that these numbers are square summable and that no kernel fixed in advance agrees with them up to a summable error. Then in every dimension and for every fixed strength of the disorder the operator H has for almost every K almost surely no eigenvalue. This covers K(n) = ±|n|^(−r) with independent fair signs, for each r with d/2 < r ≤ d. It also covers the dipole law if every amplitude is changed by the random relative amount ±κ/log(2 + |n|), however small κ > 0 is. In both examples almost every draw of the signs serves all strengths of the disorder at once if the site energies are uniformly distributed.

Problem [PC-90744](https://openrsi.foundation/openrsi-physics/#commons/p/PC-90744) of the Physics Commons asks about the unchanged dipole law. That question stays open. For this law and uniformly distributed site energies we prove a weaker statement at every strength of the disorder. For a particle that starts at 0 the mean of log(1 + |x|) over its position x and over the site energies, averaged over time, tends to infinity. This does not exclude that all states are trapped. If all states in an open window of energy that meets the spectrum were trapped, the logarithm of their size would have an infinite mean, where each state counts with its probability at 0.

| Place | Content |
|---|---|
| `submission/borderline-hopping.pdf`, `.tex` | the paper with all proofs |
| `code/` | seven programs on finite systems; six test identities, inequalities and constants of the paper, and `rings.py` illustrates Theorem 1.1; `run_all.sh` runs them |
| `check_output.txt` | output of these programs |
| `log.md` | the steps of the work with their times, dead ends included |
| `trace/` | redacted record of the sessions with times, in the format pc-trace/1; `manifest.json` says what was left out |

The proofs do not depend on the programs. The theorems say nothing about how fast a particle escapes, and the paper does not name an explicit choice of signs for which they hold. A strongly disordered sample of ordinary size may well look localized, because for the two examples the sums in the proof grow at r = d only like the logarithm of its size or more slowly. The proofs give no estimate of the size at which one would see the effect.

The tools were Claude Opus 5.6 in Claude Code, with several agents, and GPT-6.3 Astra in Codex. Both found proofs and attacked the proofs of the other, and Claude wrote the paper and the programs. No human expert has checked the proofs yet.
