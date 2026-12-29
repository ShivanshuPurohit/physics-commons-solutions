#!/bin/bash
# integrates Hamilton's equations of 200 crystals with one clock in one, two and three dimensions and of 200 rings with local clocks, and compares every contact with the contact rule; usage: ./run.sh [number of crystals]
cd "$(dirname "$0")"; export B=$(mktemp -d); for f in oneclock localclock; do c++ -O3 -march=native -std=c++17 -o "$B/$f" $f.cpp || exit 1; done
one(){ s=$1; N=$((2+s%4)); case $N in 2) m="1 1"; [ $((s%8)) -ge 4 ] && m="5 5";; 3) m="1 5 1";; 4) m="5 1 1 5";; 5) m="1 9 5 9 1";; esac; d=$((1+(s/4)%3)); case $d in 1) L=$((2+2*((s/12)%3)));; 2) L=$((2+2*((s/12)%2)));; 3) L=2;; esac; "$B/oneclock" $d $L $N 0.$((s%7)) $((1000+s)) $m; }
loc(){ s=$1; N=$((2+s%4)); case $N in 2) m="1 1"; [ $((s%8)) -ge 4 ] && m="5 5";; 3) m="1 5 1";; 4) m="5 1 1 5";; 5) m="1 9 5 9 1";; esac; L=$((3+(s/4)%5)); "$B/localclock" $L $N 0.$((s%7)) $((2000+s)) 0 0 $m; }
export -f one loc; n=${1:-200}
echo "one clock"; seq 1 $n | xargs -P 10 -I{} bash -c 'one {}'; echo "local clocks"; seq 1 $n | xargs -P 10 -I{} bash -c 'loc {}'; rm -r "$B"
