# Reproducing the checks

Start in this paper’s directory, which contains `verify/` and `submission/`. Run `shasum -a 256 -c SHA256SUMS` before generating any new files. The manifest covers the paper, inputs, code, diagnostics and redacted research record.

## Finite proof

From this folder, compile with C++20, binary64 round-to-nearest, gradual underflow and floating-point contraction disabled. Fast-math and reassociation are incompatible with the interval implementation. The default run has no network, library or GPU dependency beyond a standard C++ toolchain.

```sh
set -e
cd verify
clang++ -std=c++20 -O3 -ffp-contract=off -Wall -Wextra check.cpp -o check
./check --negative-control
./check > result.log
tail -2 result.log
grep '^  \[' result.log > printed.txt
grep '^  \[' Assembly.lean > expected.txt
diff -u expected.txt printed.txt
```

The first command after compilation should print `FALSE CLAIM REJECTED`. With a deliberately smaller local coefficient, the witness has a certified lower bound above the proposed exchange price. A full run must exit successfully and end with `VERIFIED finite-sector inequalities`. The diff checks the handoff to Lean and should be empty for the supplied data. The decimal diagnostics are for inspection only. The integer rows are checked in the program after rounding and before printing.

A trial name, for example `./check b5`, runs a single diagnostic trial. Such a run omits other trials that may be required even for pairs in its range. It cannot certify the final bound. The full program tests all thirteen trials. The trial format and thresholds are in Appendix E of the paper. The current directory must contain the supplied `profiles/` folder.

The [Clang log](evidence/clang.log) and [GCC log](evidence/gcc.log) were generated on Apple silicon with Apple Clang 21.0.0 and Homebrew GCC 16.2.0. For GCC use `g++-16` or the installed versioned equivalent in the same command. The [FTLC log](evidence/ftlc.log) uses FTLC 0.4.23 for arm64 macOS with the same options on the standalone verifier. The three standard output logs agree byte for byte. Branch timing information on standard error can vary.

### Optional MPFR replay

In `verify/` use Clang or GCC for this build with external libraries. The alternate arithmetic uses GNU MPFR with 64-bit significands and directed rounding of both computations and conversions back to binary64. It replaces interval endpoint addition, subtraction, multiplication, division, square roots, general roots and the interval for pi. The proof algorithm and parameters are shared. It is slower and may produce tighter enclosures. It requires MPFR and GMP development headers and libraries.

```sh
clang++ -std=c++20 -O3 -ffp-contract=off -DHYDROGEN_MPFR check.cpp -o check-mpfr $(pkg-config --cflags --libs mpfr gmp)
./check-mpfr > mpfr.log
```

The supplied [MPFR evidence](evidence/mpfr.log) is the concatenation of separate trial runs in table order using GNU MPFR 4.2.2. Each process exited successfully. In this mode the per-run maximum ranges over **all** pairs admitted by that one trial. Some of those values exceed the desired bound. For each pair the argument requires only one successful trial. Compare the rows with the integer table using the following commands from the verifier folder.

~~~sh
grep '^  \[' mpfr.log > directed.txt
grep '^  \[' Assembly.lean > expected.txt
diff -u expected.txt directed.txt
~~~

To check the supplied log instead, use `../evidence/mpfr.log` in the first command. The maximum after choosing the best applicable row for every pair was 0.4938187207 in the MPFR diagnostics. The primary and MPFR runs have the same final integer certificate. Floating-point rounding in the independent arithmetic does change some of the intermediate diagnostic digits.

## Optional Lean verification

Use [Chen’s source directory](https://github.com/Schuture/physics-commons-solutions/tree/5cd8b8747b2be41602ece4b387b9e9beee9abec4/PC-90676-hydrogen-stability) at exactly `5cd8b8747b2be41602ece4b387b9e9beee9abec4`. The checks below use Lean and Mathlib v4.35.0. The upstream solution is a large proof. Allow substantial memory for kernel checking. The smaller assembly check can run before recompiling it.

With a built Mathlib v4.35.0 checkout, obtain its absolute search path using `lake env printenv LEAN_PATH` inside that checkout. In a fresh directory containing the three upstream Lean files and all three local Lean files in `verify/`, set `MATHLIB_PATH` to that output and `EVIDENCE` to the absolute path of the supplied evidence directory. Use the matching Lean executable on PATH.

```sh
set -e
shasum -a 256 -c "$EVIDENCE/upstream.sha256"
export LEAN_PATH="$PWD:$MATHLIB_PATH"
lean --version
lean -j4 -s65536 -o HydrogenMatter.olean HydrogenMatter.lean
lean -j4 -s65536 -o Assembly.olean Assembly.lean
lean -j4 -s65536 -o Bulk.olean Bulk.lean
lean -j4 -s65536 -o Solution.olean Solution.lean
lean -j4 -s65536 -o Clamp.olean Clamp.lean
lean -j4 -s65536 -o CheckInputs.olean CheckInputs.lean
```

`Bulk.lean` is an optional check of the original corollary. The extra clamped check specializes the numerical and analytic steps of the upstream proof to fixed nuclei. The local assembly uses `hydrogen_bound` directly. [The printed types and axioms](evidence/lean.log) show that the final theorem assumes `Minority` and `RayBounds`. The C++ and written proofs of those estimates are separate from the Lean checks. Inspect the definitions in the supplied [assembly](verify/Assembly.lean).

## Manuscript

Run `latexmk -pdf -halt-on-error proof.tex` in the project folder. The vector table is supplied as `sectors.pdf`. To redraw it from a completed log use `python3 sectors.py` with ReportLab installed. The illustration has no role in any inequality.

## Additional checks of the local Lean accounting

The [assembly export report](evidence/assembly-export.log) concerns the three declarations below and their dependencies. It does not turn the two analytic inputs into Lean proofs. These commands run in the directory used for the Lean check, with the same Lean installation and search path.

```sh
leanexport Assembly -- HydrogenFinite.coverage HydrogenFinite.gap HydrogenFinite.assemble > assembly.ndjson
lean4lean --import assembly.ndjson
leanchecker-paranoid --from-export assembly.ndjson
con-leche assembly.ndjson
con-ron assembly.ndjson
leanchecker --from-export assembly.ndjson
```

The sixth checker, `nanoda_bin`, takes a configuration file. Run `nanoda_bin assembly-config.json` with this JSON in the same directory.

```json
{
  "use_stdin": false,
  "export_file_path": "assembly.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "num_threads": 2,
  "nat_extension": true,
  "string_extension": true
}
```

These invocations are scoped to the local assembly. Larger exports that include all of Chen’s numerical proof can have much higher memory requirements. For reproducibility the paper uses only the ordinary compile and type checks above.

## Runtime checks

For a separate check with Apple Clang, from the verifier folder run

```sh
clang++ -std=c++20 -O2 -ffp-contract=off -fsanitize=undefined,address,float-divide-by-zero -fno-sanitize-recover=all check.cpp -o check-sanitized
./check-sanitized > sanitized.log
cmp sanitized.log ../evidence/clang.log
```

The complete sanitized run exited with status zero and matched the normal report. The [standard error log](evidence/sanitizer.log) contains progress output.

## Replaying the compiled Lean modules

After the Lean build, the following additional check replays the compiled declarations in their imported environments. Each module is named explicitly. The [kernel replay log](evidence/kernel-check.log) records the successful run, including Chen’s complete Solution module.

```sh
set -e
for module in Assembly CheckInputs Clamp HydrogenMatter Solution
do
    LEAN_NUM_THREADS=2 leanchecker -v "$module"
done
```

The six-checker export comparison above concerns the local accounting only. An optional attempt to run con-ron on a much larger export including all of Chen’s proof was stopped for memory use. No verdict from that attempt is claimed.
