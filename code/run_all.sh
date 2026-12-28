#!/bin/bash
# Runs the seven programs at the same time and collects their output in order.
# Needs Python 3.10 or later with numpy. Takes less than a minute.
cd "$(dirname "$0")" || exit 1
tmp=$(mktemp -d)
names="identities averages energies halfplane counting rings rotation"
export OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2
for n in $names; do
  ( python3 "$n.py" > "$tmp/$n" 2>&1; echo "exit code $?" >> "$tmp/$n" ) &
done
wait
for n in $names; do
  echo "== $n.py"
  cat "$tmp/$n"
  echo
done
rm -r "$tmp"
