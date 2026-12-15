# Two families of minimum vertex-stable graphs for cycles

Write stab(C_n;1) for the minimum number of edges of a nonempty finite simple graph such that deleting any one vertex leaves a cycle of length n as a subgraph. Theorem 3 of [Cichacz, Görlich, Zwonek and Żak (2011)](https://home.agh.edu.pl/~zakandrz/Publikacje/stabilne_ost.pdf) gives the lower bound n + ceil(2 sqrt(n−1)). The authors explicitly left n = 15 between 23 and 24 in §5.

**Claim.** For integers a ≥ 3, b ≥ 3 with |a−b| ≤ 2 and n = ab + 3,
   
    stab(C_n;1) = n + a + b + 1.

In particular, this includes n = a² + 3 and n = a² + a + 3 for all a ≥ 3. The case a = 3, b = 4 gives n = 15 and 23 edges.

**Base core.** Start with vertices 0 through 9. Mark four edges 03, 15, 69, 78. The eleven other edges are

    01 02 14 24 26 35 37 48 59 67 89.

Here xy denotes the undirected edge {x,y}. The following table lists cyclic orders. Each row omits the indicated vertex, uses precisely three marked edges and precisely one of the links 67, 89, and contains every other vertex once. These are finite checks by reading the successive pairs, including the wraparound.

    0: 1 4 2 6 9 8 7 3 5
    1: 0 2 4 8 7 6 9 5 3
    2: 0 1 4 8 7 6 9 5 3
    3: 0 1 5 9 6 7 8 4 2
    4: 0 1 5 3 7 8 9 6 2
    5: 0 1 4 2 6 9 8 7 3
    6: 0 2 4 1 5 9 8 7 3
    7: 0 2 6 9 8 4 1 5 3
    8: 0 2 4 1 5 9 6 7 3
    9: 0 2 6 7 8 4 1 5 3

**Extension.** Put m = a−3. Replace the two links 67, 89 by a two-rail ladder with m internal columns of two vertices each. The endpoints of the rails on the left are (6,9) and on the right are (7,8) in that order if m is even, (8,7) otherwise. Consecutive columns are joined in parallel within each rail. Add one marked rung at each internal column. Finally subdivide each of the m+4 marked edges with b−2 new vertices, disjoint for each edge.

If a base vertex is deleted, use the corresponding row of the table. Replace its one link by a zigzag that switches rails via the rung in each internal column. Since the right endpoints were swapped exactly when m was odd, this joins the original endpoints of the link. For a vertex interior to an original marked edge, use the row omitting one of that edge's endpoints.

If a vertex of an internal column or its subdivided rung is deleted, pass straight through that column on a surviving rail without using its rung and zigzag in every other column. Either incoming rail can be chosen, so one choice always works. The resulting path joins 6 to 8 or 9 to 7 since it makes one fewer switch. Close it by the corresponding path below. Both paths use all ten original vertices, all four original marked edges, and neither replaced link.

    6 9 5 1 4 2 0 3 7 8
    9 6 2 0 3 5 1 4 8 7

In every case the cycle visits 9 + 2m original or ladder vertices and uses exactly 3 + m marked edges. After expanding the used edges its length is

    9 + 2m + (3 + m)(b−2) = ab + 3.

The graph is simple and has 15 + 3m + (4 + m)(b−2) = n + a + b + 1 edges. Since (a − b)² ≤ 4 < 8, we have 2 sqrt(ab + 2) > a + b. The integer lower bound from Theorem 3 therefore matches the construction.

**Independent lower-bound check for n = 15.** This follows the branch-vertex count in the cited paper. Suppose a graph with at most 22 edges works. Retain only edges on 15-cycles and discard isolated vertices, preserving all required cycles. Every retained vertex has degree at least two. No component can consist entirely of degree-two vertices: such a component is a 15-cycle and a cycle avoiding one of its vertices would need another 15 edges. For the same reason, a chain through degree-two vertices cannot end at the same branch vertex (a vertex of degree ≥ 3) at both ends: the chain would itself form a 15-cycle and deleting its branch vertex forces an edge-disjoint one.

Let N be the order and B the number of branch vertices. Every degree-two vertex belongs to a unique maximal chain with two distinct branch endpoints. Deleting a branch vertex makes all internal vertices of all chains incident to it unavailable for any remaining cycle, hence each branch has at most N−16 such vertices. Double-counting gives 2(N−B) ≤ B(N−16). By the degree sum, B ≤ 2(22−N), so N ≤ (22−N)(N−14) since N ≥ 16. But N − (22−N)(N−14) = (N−17)(N−18)+2 > 0 for integer N, a contradiction.
