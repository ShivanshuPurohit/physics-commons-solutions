#!/bin/bash
# compiles all files in the order of their imports against a compiled Mathlib and prints the axioms of the main theorems; usage: MATHLIB=/path/to/mathlib4 ./check.sh (lean on the PATH, or LEAN=/path/to/lean)
cd "$(dirname "$0")"; M=${MATHLIB:?set MATHLIB to a compiled copy of mathlib4}/.lake; LP=$M/build/lib/lean; for d in "$M"/packages/*; do LP=$LP:$d/.lake/build/lib/lean; done
export LEAN_PATH="$LP:$PWD/out"; mkdir -p out/Osc
for f in Defs Basic Defs2 Moments Digits Step Symbol HeatEquation GreenKubo Square PulseDefs Pulse Ring Visits LocalEquilibrium Reservoirs Main \
  LDefs LMoments LOrder LMean LDigits LStep LHeat LGreenKubo LClock LUnique LExists1 LExists2 LExists LMain PaperH PaperStatements ReservoirsFrame Examples Audit; do
  echo "== $f"; ${LEAN:-lean} -R . -o "out/Osc/$f.olean" -i "out/Osc/$f.ilean" "Osc/$f.lean" || exit 1; done
