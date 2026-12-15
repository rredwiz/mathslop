#!/bin/sh
set -eu
export LC_ALL=C
lean Bounds.lean > checked.log
cmp checked.log lean.log
python3 generate.py > from-python
g++ -std=c++17 -O3 midpoint.cpp -o midpoint
./midpoint > from-cpp
cmp from-python cases
cmp from-cpp cases
g++ -std=c++17 -O3 -march=native determinant.cpp -o determinant
./determinant < from-python 2> determinant-check.log
cmp determinant-check.log determinant.log
g++ -std=c++17 -O3 -march=native walk.cpp -o walk
./walk < from-cpp > walk-check.log
cmp walk-check.log walk.log
awk '{s+=$3} END {print NR,"determinant profiles,",s,"nodes"}' determinant-check.log
awk '{s+=$1} END {print NR,"walk profiles,",s,"nodes"}' walk-check.log
echo 'Both replays agree with the archived results.'
