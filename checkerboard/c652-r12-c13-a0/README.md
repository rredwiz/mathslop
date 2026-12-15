# Checkerboard subcase c652-r12-c13-a0

**Scope:** a reproducible, computer-assisted exclusion of one listed branch, not a proof of the full 22×22 problem, not a priority claim, and not an end-to-end Lean proof. The Lean file verifies the mathematical margin bounds and the join conditions; the remaining two independent finite enumerations use ordinary code.

**Plain English:** Suppose 34 checkers of one color fit the board without three lying on any straight line, and impose the additional restrictions below. The same pieces have to balance on four sets of lines simultaneously. Just 255 line-count lists pass the balance checks. Two searches tried to fill them and both ran out of options in every list.

### Exact definition
Choose 34 distinct points with x,y in {0,...,21}, x+y even. No three may lie on a line of any slope. Require (2,2) and (3,3); 13 doubled x-values (columns), 12 doubled y-values (rows), 16 doubled diagonals in each diagonal direction. Exclude all 12 squares with |x-y|=2 and 16 ≤ x+y ≤ 26; this is **A=0**. No ordering or symmetry cut. See the public [remaining keys](https://github.com/Grisha-Pochuev/monochromatic-no-three-in-line-solver/blob/main/22x22/runs/2026-10-23-run-39986872577/remaining_keys.txt), [subcase definitions](https://github.com/Grisha-Pochuev/monochromatic-no-three-in-line-solver/blob/main/22x22/prove_upper_22x22_child652_subcase.py), [diagonal keys](https://github.com/Grisha-Pochuev/monochromatic-no-three-in-line-solver/blob/main/22x22/upper_certificate_34_four_direction.json), and [status](https://github.com/Grisha-Pochuev/monochromatic-no-three-in-line-solver/blob/main/START_HERE.md).

### Reduction

Let u=(x+y)/2 and v=(x-y)/2. The four histograms are stored in order x, y, u, v, starting at 0, 0, 0, −10 respectively. Their lengths are 22, 22, 22, 21. A family with t doubled lines has 34−2t singles; all other entries vanish. The mandatory pair implies x,y,u counts at indices 2,3 are positive and v=0 is doubled.

Write X,Y,U,V for the sums of (x−h)²,(y−h)²,(u−h)²,v². Then X+Y=2(U+V) by expansion. For h=11, X≤1722 and Y≤1697 by filling the furthest lines first. U,V≥833 by filling the nearest first. Hence X≥1635, Y≥1610, and U,V≤876. A simple alternative proof of these extremal bounds: for a line of weight w and count c in {0,1,2} we have
- wc ≤ 25[c=2]+w+max(w−25,0);
- 81c ≤ wc+17[c=2]+max(81−w,0)+max(64−w,0).

Summation gives the bounds above. Bounds.lean proves them for arbitrary lists of 34 checkerboard points satisfying the four line-cap and double-count hypotheses. Its second theorem proves the three join tests: sum x = sum u + sum v, sum y = sum u − sum v, and equal counts of odd x and odd y. Lean indexes v by v+10. The checks require neither a symmetry assumption nor the A condition. Lean 4.19.0 reports only standard axioms for both theorems.

generate.py enumerates the doubled lines and the exceptional empty column or singly occupied diagonals with h=11. As a cross-check, midpoint.cpp independently assigns all occupancy counts recursively using h=10.5, multiplying the squares by 4 to stay integral. Its respective extrema are 6834,6754 (upper) and 3298,3332 (lower), giving X≥6506, Y≥6426, U≤3462, V≤3496 in those units. Both join the four marginal histograms on the exact identities, the fixed-pair requirements and the parity check. They produce **the same 255 vectors**, before imposing A=0. This count does not say the vectors are realizable.

### Exhaustion

Both programs share the general strategy of the adjacent r=c=12 experiment. They first forbid all squares contributing to A. Each branch tracks selected points, available points, and outstanding counts on every line in the four families. Taking a point removes it, cuts off saturated lines and excludes third points collinear with it and any previous selection. A line with fewer candidates than needed excludes the branch. Otherwise, choose a line requiring more points and branch on its first selected candidate in a fixed order, skipping all preceding candidates. Each possible completion has a first such point; if k of m candidates are needed the first cannot occur beyond m−k+1.

- determinant.cpp uses exact cross-products for collinearity. It starts with (2,2),(3,3), forces fully constrained lines in the same call, and visited 13,944,744 nodes.
- walk.cpp uses steps along primitive integer directions and ordinary bitsets. It restricts the doubled v=0 to just (2,2),(3,3), uses the smallest slack first, and visited 15,271,396 nodes.

Both exhausted all 255 histograms with no 34-point set. Different notions of nodes lead to different counts. The logs are evidence of completed computation, not proof certificates. The remaining gap to a formally verified exclusion is to verify completeness of histogram generation and completeness/execution of the point search in a proof assistant.

### Reproduce
On Linux with Python 3, GCC (GNU C++17, libstdc++), and Lean 4.19.0, extract, review the files, then run `sh replay.sh` with lean on PATH. Do not disable assertions. The script checks generated profiles and node logs against the archived versions. There are no binary dependencies to download beyond these tools.
