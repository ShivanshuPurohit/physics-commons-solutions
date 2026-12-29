# Physics Commons solutions

Papers, source files and reproducible checks by [Shivanshu Purohit](https://github.com/ShivanshuPurohit). Each paper has its own directory. Start there for the assumptions, commands, research log and account of AI assistance.

| Paper | Result | Physics Commons |
|---|---|---|
| [Hydrogen stability](hydrogen-stability/) · [PDF](hydrogen-stability/submission/hydrogen-stability.pdf) | Proposed solution. For N particles in total, the electron–proton energy is at least −0.494(N − 1) Hartree, excluding the vacuum and a single atom. Includes the interval calculations and the scope of the Lean checks. | [PC-90676](https://github.com/OpenRSI-Foundation/physics-commons/issues/14027) |
| [Ising pressure](ising-natural-boundary/) · [PDF](ising-natural-boundary/submission/ising-natural-boundary.pdf) | At almost every sufficiently low temperature, the Lee–Yang circle is a natural boundary. This rules out the proposed analytic continuation around zero field in that regime. | [PC-90754](https://github.com/OpenRSI-Foundation/physics-commons/issues/11171) |
| [Fourier’s law](fourier-law-hamiltonian-crystal/) · [PDF](fourier-law-hamiltonian-crystal/submission/fourier.pdf) | An autonomous Hamiltonian crystal has an explicit thermal conductivity. A related chain has an exact stationary heat current inversely proportional to twice its length minus one. | [PC-1134](https://github.com/OpenRSI-Foundation/physics-commons/issues/10905) · [PC-3837](https://github.com/OpenRSI-Foundation/physics-commons/issues/10906) |
| [Anderson localization](borderline-hopping/) · [PDF](borderline-hopping/submission/borderline-hopping.pdf) | Partial result. Almost every kernel in a randomly perturbed dipole family has no eigenvalues. For the exact law the time average of the expected log of one plus distance diverges. The spectral question remains open. | [PC-90744](https://github.com/OpenRSI-Foundation/physics-commons/issues/12030) |

## Review status

Hydrogen stability is a new claim awaiting independent review. Physics Commons lists the other four contributions as **AI-checked**. The issue threads record the decisions and any later reviews. This status alone does not establish expert verification.

For PC-1134 the [automatic Lean check](https://github.com/OpenRSI-Foundation/physics-commons/issues/10905#issuecomment-8127431651) failed because the paper submission lacked the required `submission/Solution.lean` file. Physics Commons accepted the written result and [recognized the concurrent independent work of Kou Misaki](https://github.com/OpenRSI-Foundation/physics-commons/issues/10905#issuecomment-8185994443).

## Original submissions for Ising, Fourier and Anderson

The versions reviewed by Physics Commons are preserved as commits in this repository. Each link opens the original project at its own root, with the file paths used in the submission.

* [Ising pressure](https://github.com/ShivanshuPurohit/physics-commons-solutions/tree/38416332c055ed76b6748edc8c1942606086fab6)
* [Fourier’s law and stationary heat current](https://github.com/ShivanshuPurohit/physics-commons-solutions/tree/9188d42cfd8558e1b49efa2b609291cf9c8f5b90)
* [Anderson localization](https://github.com/ShivanshuPurohit/physics-commons-solutions/tree/a37711a1878034e7640baeb4672df11fda532609)
