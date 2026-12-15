# One checkerboard subcase: 652, r=c=12, any A

Source: [Oct 27 audit](https://github.com/Grisha-Pochuev/monochromatic-no-three-in-line-solver/blob/main/START_HERE.md) and [remaining keys](https://github.com/Grisha-Pochuev/monochromatic-no-three-in-line-solver/blob/main/22x22/runs/2026-10-23-run-39986872577/remaining_keys.txt). The key of interest is c652-r12-c12-a1. No symmetry breaks, no novelty or Lean claim. This does not eliminate child 652 as a whole.

**Claim checked computationally.** On 0..21 squared, select 34 even-checkerboard points, no three collinear. Require (2,2) and (3,3), exactly 12 doubled rows and 12 doubled columns, and 16 doubled diagonals in each diagonal direction. There is no such selection, regardless of the additional statistic A.

**Reduction.** Set u=(x+y)/2 and v=(x-y)/2. Each x and y count vector has 12 twos and 10 ones. Each u and v count vector has 16 twos, two ones, and zeros elsewhere. Define X,Y,U,V as the sums over selected points of (x-11)^2, (y-11)^2, (u-11)^2, and v^2 respectively. Then X+Y=2(U+V) pointwise after summation. The maximum X or Y is 1697: take one of every coordinate, then double the 12 farthest. The minimum U or V is 833: occupy the 18 nearest and double the 16 nearest. Thus X,Y >= 1635 and U,V <= 864.

The two generators enumerate those count vectors with these bounds, keeping only u=2,3 occupied and v=0 doubled as required. They check the square identity, sum x = sum u + sum v, sum y = sum u - sum v, and equal numbers of odd x and y. Exactly eight count profiles remain. The faster generator prunes doubled-coordinate sets if their excess cost alone exceeds the available budget; recheck.py uses direct enumeration.

**Exhaustion.** For each profile, start with the two prescribed points (or restrict v=0 to exactly these two). Maintain remaining line counts and possible points. Selecting a point removes all further points on the line joining it to any previous selection, and removes all cells of a filled line. A line with fewer candidates than its remaining count cuts a branch. Choose a line needing at least one more point and branch on its first selected candidate, removing skipped candidates. This covers every completion. The alternate verifier walks by primitive integer steps along lines rather than checking determinants. Both search programs find no 34-point set. The logs report node counts, not formal proof terms. No floating-point LP outcome is used.

**Reproduce** (Python 3.10+, GNU g++ 17 mode on Linux):

    python3 make_in.py > cases
    python3 recheck.py
    g++ -std=c++17 -O3 -march=native allA.cpp -o allA
    ./allA < cases
    g++ -std=c++17 -O3 -march=native verify.cpp -o verify
    ./verify < cases

The first search prints eight node counts to stderr, or a witness on stdout. The second prints eight no-solution lines, or stops and reports a candidate. Compare to the included logs. A checked Lean proof and independent public-status review remain separate tasks.
