# Independent diagnostics

From the paper’s directory, run `python3 tests/accounting.py` for a quick check with only the standard library. It reads the two manuscript tables, the trial files, the C++ settings, the Lean rows and the four numerical reports. It recomputes the maximum after rounding with exact rational arithmetic. This checks the transcription and case split. It assumes that the five prices in each row are valid.

These tests look for implementation errors. Successful spot checks cannot replace the full interval run. Both programs use the same [thirteen trials](../verify/trials.hpp) as the verifier. Run the commands in the folder **containing** the verifier directory. The ray check also uses NumPy. The second pipe streams the fluxes directly to Python.

```sh
set -eo pipefail
clang++ -std=c++20 -O3 -ffp-contract=off tests/samples.cpp -o samples
./samples | python3 tests/distance.py
clang++ -std=c++20 -O3 -ffp-contract=off tests/raydata.cpp -o raydata
./raydata | python3 tests/rayintegrals.py
```

The first program checks the quadratic energy bound on boxes containing 975 known profiles and tests 195,000 bounds on potential differences. It also exports randomly chosen and boundary shell pairs to the distance check. That check integrates in the distance between the two points using an inclusion-exclusion formula on four intersections of balls. It uses 64-decimal-digit arithmetic and Gauss quadrature. It bypasses the radial primitive and inverse-radius interpolation used to build the angular tables.

The second program exports the actual fluxes at selected radii, including adjacent pairs every ten mesh steps. Python integrates the pressure along each ray by direct quadrature. It computes the field cost as the integral to R of (1−P)²/(2r²) plus (1/2−g(R))/R. This avoids the field-tail subtraction used in the verifier. The tests share the trial data and fluxes with the verifier. The run covered 9,664 mesh rays and 25,170 interpolated rays.

For the infinite extension, the direct integral to 4.8 is corrected by adding back the full remaining field energy and tested against the corresponding infinite-ray price in the supplied Clang report. This is a diagnostic for the exterior boundary term. The last finite mesh point itself has a smaller field cost.
