# A strict hydrogen stability bound for electrons and protons

[Paper](submission/hydrogen-stability.pdf) · [Run the verifier](REPLAY.md) · [Results](check_output.txt) · [Lean checks](evidence/lean.log) · [Research log](log.md)

**Proposed solution to [Physics Commons PC-90676](https://github.com/OpenRSI-Foundation/physics-commons/issues/5287).** For spin-½ electrons and protons with mass ratio 1836.15 and bare Coulomb interactions, excluding the vacuum and the single atom, the proposed bound in Hartree is

$$
H_{n,p} \ge -0.494(n+p-1),\qquad 0.494 < 0.99\,\frac{183615}{367430}.
$$

This is [Fefferman’s stability hypothesis](https://ems.press/journals/rmi/articles/10751) in the form of [Brydges and Martin, inequality (7.33)](https://arxiv.org/pdf/cond-mat/9904122#page=105). The argument is computer-assisted and awaits independent expert review. There is no official checking program for this problem.

For a common chemical potential between $-183615/367430$ and $-0.494$ Hartree, the atom therefore minimizes $E_{n,p}-\mu(n+p)$ strictly over all nonempty particle counts. Corollary 2 gives the gap. This supplies the stability input used in the low-temperature discussion of the atomic phase.

## What changes

[Qian](https://github.com/OpenRSI-Foundation/physics-commons/issues/5642) covers one electron or one proton. [Damböck](https://github.com/OpenRSI-Foundation/physics-commons/issues/5944) covers three through five particles. [Chen](https://github.com/OpenRSI-Foundation/physics-commons/issues/6374) gives the bulk estimate from 13 particles onward. [Ma](https://github.com/OpenRSI-Foundation/physics-commons/issues/13321) has proposed the two-proton row. The remaining range in these statements consists of 35 pairs with 6 through 12 particles, at least two electrons and at least three protons. The draft covers all 35 and also redoes the smaller cases and two-proton row. Extending the calculation through total 14 makes the gap from hydrogen larger than one percent.

For the finite range, replace each electron by a uniform ball. The smeared charge fluctuates around its mean. Integration by parts on a Fourier mode gives a positive lower bound on the energy of those fluctuations in terms of a screened Coulomb kernel. This is Lemma 4.1. In addition, keep the repulsion lost by smearing. Its unlike-spin part improves a conditional kinetic bound. The equal-spin part controls the error from overlapping pressure corrections. The remaining nonlocal term sees the total number of electrons. Rearrangement, averaging with a quantified error and a search over necessary conditions at a maximum give a rigorous upper bound on that term. Separately, a one-dimensional inequality holds on each ray of every nuclear Voronoi cell. This covers arbitrary proton positions without sampling molecular shapes.

| Range | Bound on the binding cost divided by the total count minus one |
|---|---|
| One species absent | The energy is nonnegative |
| One electron, at least two protons | At most 0.49 from a square and a two-radius check |
| One proton, at least three electrons | At most 0.375 from the hydrogen spectrum |
| Two electrons and one proton, or both counts at least two through total 14 | Below 0.494 in all 67 cases. The largest computed upper bound is 0.49381873 at six electrons and seven protons |
| Total at least 15 | Below 0.49313 by [Chen’s theorem](https://github.com/Schuture/physics-commons-solutions/blob/5cd8b8747b2be41602ece4b387b9e9beee9abec4/PC-90676-hydrogen-stability/Solution.lean#L40807) |

Every entry concerns an upper bound on the magnitude of binding. None is a predicted molecular energy.

## Verification boundary

* The C++20 program checks interval inequalities and prints thirteen outward-rounded rows. Its trial functions may be chosen by ordinary floating-point optimization. The final inequalities are checked directly on the chosen functions. [Clang](evidence/clang.log), [GCC](evidence/gcc.log) and [FTLC](evidence/ftlc.log) agree byte for byte. The [MPFR replay](evidence/mpfr.log) with separate arithmetic produced exactly the same thirteen integer rows.
* [Assembly.lean](verify/Assembly.lean) checks by kernel reduction that the thirteen rows suffice, proves nonnegativity when a species is absent and combines the bounds. The [assembly log](evidence/assembly.log) records the axioms.
* [CheckInputs.lean](verify/CheckInputs.lean) imports the pinned Lean proof by Chen, checks the bulk and localized spinless kinetic constants, and specializes the assembly. The upstream proof was recompiled locally. No new axiom is introduced.
* The final Lean theorem has **two explicit hypotheses**. The paper supplies the estimates for one minority particle and the interval-based ray bounds. Neither the new analytic reductions nor the C++ calculations are formalized in Lean. The code and proof should both be checked by an independent reviewer.

The same coefficient holds with the positive charges clamped at arbitrary distinct positions. [Clamp.lean](verify/Clamp.lean) extracts Chen’s clamped conclusion using his certified tables, before restoring nuclear motion. The [clamped check](evidence/clamp.log) uses the same three standard axioms. Thus positive charges need no exchange symmetry for this bound. For any mass ratio above 247/3 the coefficient lies strictly below that atom’s binding energy.

For a quick check run `python3 tests/accounting.py` here. It checks the paper and all four numerical reports against the Lean table and recomputes the final comparison with exact fractions. The largest rounded bound is $2962919/6000000$ at $(6,7)$. Within the 35 intermediate pairs the largest is $345661/700000$ at $(4,4)$. The [other diagnostic tests](tests/README.md) compare the angular tables and ray bounds with direct quadrature and exercise the search on known profiles. [Results](evidence/diagnostics.log) are included.

The most sensitive checks are the fluctuation bound and spin-pressure weights in §4, the passage to shell averages and the maximizing equations in §6, the shifted difference inequality in Appendix C, and the exterior field on infinite rays in Appendix D. [Reproduction details](REPLAY.md) include a deliberately false exchange bound that the verifier must reject.

The editable manuscript is [proof.tex](proof.tex), with [verification details](verification.tex) and [references](references.tex). The proof packet contains all data needed for the finite calculation. The upstream Lean source is identified by commit and hashes.

## Attribution and research record

Shivanshu Purohit, independent researcher. The proof search, manuscript and checks used OpenAI Codex with GPT-6.3 Astra. Earlier problem selection and exploratory calculations used Claude Code. The [timestamped record](trace/session.jsonl) contains selected research messages, calls and results. Its [manifest](trace/manifest.json) lists the omissions. Some early approaches failed. Use the final verifier and paper for the claim.

The one-electron estimate modifies [Qian’s field](https://github.com/QingyunQian/OpenProblemHunter/blob/f27745b9685411ca155b8b6db626ff94cd62a3b2/problems/PC-090676-result/proof.md). The conditional kinetic and Voronoi arguments build on [Yixiong Chen’s solution](https://github.com/Schuture/physics-commons-solutions/tree/5cd8b8747b2be41602ece4b387b9e9beee9abec4/PC-90676-hydrogen-stability). The local `verify/Clamp.lean` adapts the last steps of Chen’s `Solution.lean` to extract the fixed-proton estimate before adding nuclear kinetic energy. See [the upstream Apache 2.0 license](LICENSES/Chen-Apache-2.0.txt). The full upstream proof is a separate download.
