# A365236 through n = 11: a finite search without a side-length cap

**Claim.** Let a(n) be the minimum number of extra positive integer-sided squares needed to tile a rectangle together with one square of each side 1 through n. Repetitions and extras larger than n are allowed. The computer-assisted values for n = 1 through 11 are

    0, 1, 1, 3, 2, 4, 3, 3, 4, 3, 4.

This note separates the explicit constructions from the exhaustive lower bound. It does not claim priority or a Lean formalization of the lower bound.

## Constructions

For n = 10, a 15 by 30 rectangle works with the extra sides 2, 5, 6. Write each tile as (left, bottom, side):

    (0,0,10)  (10,0,5)  (10,5,5)  (0,10,9)  (9,10,6)  (9,16,6)
    (0,19,4)  (4,19,2)  (6,19,3)  (4,21,2)  (6,22,1)  (7,22,8)
    (0,23,7)

This alone rules out the suggested minimum of 5. For all eleven cases, upper.py lists integer coordinates and counts coverage of every unit cell with multiplicity. The n = 11 tiling is a transpose of [Thomas Scheuerle's diagram](https://oeis.org/A365236/a365236_12.png). Earlier side multisets come from [OEIS A365236](https://oeis.org/A365236), whose warning concerns restricting the extra sizes.

## Why finitely many tests suffice

**1. Count boundary segments.** Consider a tiling by d squares. All sides are parallel to the two directions of the rectangle. Indeed, alignment propagates across every shared edge of positive length, and any two tile interiors can be joined by a path inside the rectangle crossing edges away from vertices.

Take maximal connected straight segments of the union of tile boundaries, including the four outer sides. Let H,V count horizontal and vertical segments. Let T count junctions where one segment terminates at the interior of another (including on the outer sides) and C count crossings. Every tile corner lies at one of the four outer corners, a T-junction, or a crossing. Counting corners and then segment endpoints gives

    4d = 4 + 2T + 4C,          2(H + V) = 8 + T.

Thus H + V = d + 3 - C. Rotate if needed so H ≤ floor((d+3)/2). For d ≤ 14 this gives H ≤ 8.

**2. Convert geometry to a graph.** Following the electrical-network method of [Brooks, Smith, Stone and Tutte, The Dissection of Rectangles into Squares (1940)](https://carlo-hamalainen.net/stuff/Brooks%2C%20Smith%2C%20Stone%2C%20Tutte%20-%20The%20dissection%20of%20rectangles%20into%20squares%20%281940%29.pdf), make each horizontal segment a vertex and each square an edge joining its top and bottom. Parallel edges are allowed. The graph is connected: going upward from any segment except the top, some incident tile leads strictly higher, so the finite ascent terminates at the top.

Give vertices their geometric heights h. Each edge has absolute height difference equal to its tile side. At an interior segment, the sum of the sides immediately above equals the sum immediately below: both are the length of the segment. At the top and bottom the imbalance is the rectangle width W, with opposite signs. Hence, with graph Laplacian L, top s and bottom t,

    L h = W (e_s - e_t).

Fix one vertex height to zero by translation. The reduced Laplacian A is positive definite: its quadratic form is the sum of squared edge differences, and the only constant function zero at the grounded vertex is zero. Consequently h is determined up to scale and translation by the graph and the poles. Exchanging s,t does not change absolute differences.

**3. Enumerate a superset.** Every parallel class has a single side length, so the underlying simple graph needs at least n edges. For each d, lower.cpp generates every connected simple graph on 2 to floor((d+3)/2) vertices with n to d edges, up to relabeling. Every connected graph of order at least two has a vertex whose deletion preserves connectedness (a spanning-tree leaf). Thus adding a vertex with every nonempty neighbor set to each smaller graph is complete. To remove duplicates the program takes the least adjacency mask over all orderings of tied degrees after sorting vertices by degree. It then tries every positive edge multiplicity assignment summing to d and every unordered pair of poles. Planarity is not required for rejection: even impossible graphs are allowed.

**4. Exact test.** The program uses integer elimination and checks, for every multigraph, a positive p and an integer matrix X satisfying A X = p I by multiplying directly from the edges. Set the grounded voltage to zero and the others to X times the reduced vector e_s − e_t. These voltages are p/W times the translated physical heights. Reject any zero edge difference. Let q be the smallest absolute edge difference. Every valid tiling has smallest side exactly 1, so the edge differences must include q, 2q, ..., nq. The program imposes no size cap on other differences. It does not assume a graph passing this necessary test is drawable.

**Arithmetic and checks.** The augmented matrix [A | I] has at most seven rows, each of Euclidean norm at most sqrt(2·14²+1) < 20. Fraction-free elimination uses minors of order at most seven. By Hadamard's bound these have magnitude ≤ 20⁷, and the two-product numerator has magnitude ≤ 2·20¹⁴ < 2⁶³. Every division is checked for exactness. The direct matrix check independently certifies the scaled inverse used by the test. The compiler commands below include a runtime check for undefined behavior.

## Reproduce

Run from this directory with Python 3 and GCC supporting C++17:

    python3 upper.py > observed-upper.txt
    diff -u upper.txt observed-upper.txt
    g++ -std=c++17 -O3 -Wall -Wextra -pedantic -fsanitize=undefined -fno-sanitize-recover=all lower.cpp -o lower
    ./lower > observed-lower.txt
    diff -u lower.txt observed-lower.txt

All 13,739,567 graph/pole trials in the exclusion part of lower.txt fail the necessary test. For each d the smallest applicable n suffices: larger mandatory sets contain the smaller set. In particular for d = 10, 11, 12 the tests exclude n = 8, 9, 9 respectively, and hence exclude n = 10 as well. For d = 13, 14 they exclude n = 11. A tiling with fewer than n squares is impossible. Positive controls find candidates for all known constructions through 14 tiles; existence itself follows from upper.py, not the positive controls. This establishes the stated minima by exhaustive computation.

