# Research log for PC-90676

All times are UTC on 29 December 2026. The [session record](trace/session.jsonl) shows the development of the estimates, including failed approaches. The [manifest](trace/manifest.json) explains what was omitted. Use the final [paper](submission/hydrogen-stability.pdf) and [verifier](verify/check.cpp) for the proposed proof.

## Choosing the problem

**12:58–13:01.** Compared the earlier claims with [the statement](https://github.com/OpenRSI-Foundation/physics-commons/issues/5287). Qian covered a single minority particle, Damböck covered small totals, Chen covered totals at least 13 and Ma had proposed a two-proton result. These scopes left 35 pairs with 6 through 12 particles. An earlier exploration with Claude Code included numerical profiles, a survey of methods and estimates on selected geometries. It did not certify the missing range.

## From trial profiles to estimates

**13:02–13:20.** Revisited Chen’s localized kinetic estimate and numerical profiles. Tested smearing the electrons with a ball of fixed radius, conditional pressure and direct geometric bounds. Testing symmetric molecules would leave arbitrary proton positions untreated. The positive interaction between equal spins can pay for the error when several pressure gains overlap. A parameter in the pressure test changes the residual nonlocal cost.

**13:21–13:43.** Tested the remaining exchange term on decreasing radial densities, and the field and local kinetic energy along individual Voronoi rays. The finite electron count improved the exchange bound. Explored linear estimates, a spectral bound and an ordered search over radial step profiles. For a common direction almost every set of rays has exactly one infinite member. This permits separate costs for the finite and infinite rays.

**13:45–14:08.** Bounded the error of averaging by a difference of Newton energies and used concavity in inverse radius to enclose shell averages. Derived necessary conditions at a maximum and implemented a branch search. A deliberately false three-electron bound first passed, revealing a missing factor of two in the mass shift in the potential difference. Corrected the identity, added a normalized witness and rejected that calculation. The [negative control](evidence/control.log) now gives a lower bound exceeding 0.01067 against the false threshold 0.004.

**14:09–14:32.** The first 42-pair calculation used the kinetic estimate in [issue 804](https://github.com/OpenRSI-Foundation/physics-commons/issues/804). Replaced it with [Read and Schulz, Theorem 2](https://arxiv.org/html/2609.10478v2#Thmtheorem2) and a separate shooting enclosure for a single orbital. Adapted Qian’s one-electron square. Found a second error in the ray tail. The favorable field contribution at the last finite knot disappears at infinity, even when the exterior pressure vanishes. Restored the entire field tail. Earlier numbers are superseded. The corrected calculation then covered 46 pairs through total 12.

## Checking the argument and strengthening the coefficient

**14:32–14:57.** Checked the spin and mass conventions against Chen’s definitions at commit `5cd8b8747b2be41602ece4b387b9e9beee9abec4`. Built the Lean proof and added the finite accounting. The C++ verifier rounds each price up to integer millionths and checks the direction of rounding. Restricted the Lean row hypothesis to costs within the dilation budget. Started alternate arithmetic and sanitizer checks.

**15:03–15:16.** Tried an additional average over inverse ray lengths. The more useful improvement was a lower bound on the energy of the fluctuations of the smeared electrons. An integration by parts for the Fourier mode gives the screened Coulomb term in Lemma 4.1. Extended the finite range through total 14, changed the one-electron field and replaced a failed 12-electron trial. The thirteen rows now cover 67 pairs with a largest reported upper bound of 0.4938187229.

**15:17–15:32.** Extracted the fixed-nuclei bound from Chen’s proof, compared Clang, GCC and FTLC reports, and checked all thirteen rows with directed MPFR arithmetic. Included the chemical-potential corollary. Compared the angular tables with an integral based on intersections of balls, and compared the mesh and interpolated ray costs with direct quadrature.

**15:33–15:51.** Ran the verifier under sanitizers and replayed it from an unpacked copy without exploratory scripts. A deliberately reintroduced factor-of-two error triggered the witness test. Added an explicit check of the infinite endpoint. The ordinary Lean kernel replay passed for the upstream solution and local modules. Six checkers accepted the smaller export of the accounting declarations. An optional check of a much larger export was stopped for memory use and yielded no verdict.

**16:24.** The earlier 0.499 version also passed its alternate arithmetic check. It is superseded by the 0.494 argument here. Another search found no earlier full claim. That search cannot establish priority.

## Review of the submission copy

Rechecked the original normalization, the problem statement and the scopes of the earlier claims. A clean build with C++ library hardening enabled rejected the false bound and reproduced the supplied report byte for byte. A separate build of the manuscript reproduced the PDF. The numerical certificate requires the analytic reductions in the paper. The Lean theorem assumes the two finite estimates explicitly. Independent expert verification is pending.
