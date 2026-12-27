#!/bin/bash
# all simulations of the table in the paper, ten at a time (about five minutes on ten cores); usage: ./table.sh > table.txt
cd "$(dirname "$0")"; B=$(mktemp -d); for f in osc local_clocks perturb; do cc -O3 -march=native -o "$B/$f" $f.c -lm || exit 1; done; cp flow.py "$B/"; cd "$B"
i=0; while read -r l; do [ -z "$l" ] && continue; i=$((i+1)); printf '%02d %s\n' $i "$l"; done > list <<'L'
osc 11 1 1 64 100 600000 2 0 0
osc 12 1 1 64 100 600000 3 0.7 0
osc 13 1 2 16 50 300000 2 0.7 0
osc 14 1 3 8 30 150000 3 0 1
osc 15 3 1 64 512 200000 2 0 0
osc 16 3 1 64 512 200000 3 0.7 0
osc 17 3 2 32 64 50000 2 0 0
osc 18 3 3 16 16 32000 3 0 1
osc 19 4 1 5 3000 3000 2 0 0 1.5 0.5
osc 20 4 1 10 3000 3000 3 0 1 1.5 0.5
osc 21 4 1 40 3000 3000 2 0.7 0 1.5 0.5
local_clocks 22 1 64 100 400000 2 0
local_clocks 23 1 63 100 400000 3 0
local_clocks 24 3 64 512 150000 2 0
local_clocks 25 3 65 528 150000 2 0.7
local_clocks 26 3 64 512 100000 2 0 1
local_clocks 27 4 5 3000 250000 2 0
local_clocks 28 4 10 3000 200000 3 0 0 1
local_clocks 29 4 20 3000 120000 2 0.7
perturb 31 64 300 40000 0 0
perturb 32 64 300 40000 0.05 0
perturb 33 64 300 40000 0 0.05
perturb 34 64 300 40000 0.05 0.05
perturb 35 64 300 40000 -0.05 0
perturb 36 64 300 40000 -0.05 -0.05
perturb 101 64 300 40000 0.05 0.05
perturb 102 64 300 40000 0.05 0.05
perturb 103 64 300 40000 0.05 0.05
perturb 104 64 300 40000 0.05 0.05
perturb 105 64 300 40000 0.05 0.05
perturb 106 64 300 40000 0.05 0.05
perturb 101 64 300 40000 -0.05 -0.05
perturb 102 64 300 40000 -0.05 -0.05
perturb 103 64 300 40000 -0.05 -0.05
perturb 104 64 300 40000 -0.05 -0.05
perturb 105 64 300 40000 -0.05 -0.05
perturb 106 64 300 40000 -0.05 -0.05
python3 flow.py
L
xargs -P 10 -I{} bash -c 'set -- {}; n=$1; shift; c=$1; shift; case $c in python3) python3 "$@";; *) ./$c "$@";; esac > out.$n' < list
while read -r n l; do echo "\$ $l"; cat out.$n; done < list; rm -r "$B"
