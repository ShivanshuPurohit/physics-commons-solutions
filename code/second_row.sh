#!/bin/bash
# the second row of the table once more, with 56 times as many crystals and two more digits (about 80 seconds on 14 cores); usage: ./second_row.sh > second_row.txt
cd "$(dirname "$0")"; B=$(mktemp -d); sed 's/%\.4f/%.6f/g' osc.c > "$B/osc.c"; cc -O3 -march=native -o "$B/osc" "$B/osc.c" -lm || exit 1
for s in $(seq 201 214); do "$B/osc" $s 1 1 64 100 2400000 3 0.7 0 > "$B/out.$s" & done; wait
cat "$B"/out.* | grep '^GK'
cat "$B"/out.* | awk '/^GK/ {for(i=1;i<=NF;i++) if($i ~ /\+-/) {split($i,a,"[+]-"); s+=a[1]; e+=a[2]*a[2]; n++; break}} END {printf "mean of %d runs %.6f+-%.6f\n",n,s/n,sqrt(e)/n}'
