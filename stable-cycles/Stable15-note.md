# A 23-edge vertex-stable graph for the 15-cycle

**Claim.** The minimum number of edges of a finite simple graph in which a
15-cycle remains after deleting any one vertex is 23. This is the parameter
`stab(C15;1)` from the paper linked below. This is a working note, not a
publication or a priority claim.

## Upper bound
Take vertices 0 through 9 and the 15 core edges
01, 02, 03, 14, 15, 24, 26, 35, 37, 48, 59, 67, 69, 78, 89.
Replace each of 03, 15, 69, 78 with a length-three path, using two
fresh vertices for each replacement. The result has 18 vertices and 23 edges.
The JSON file gives an explicit 15-cycle avoiding each of its 18 vertices.
The check is only that each listed cycle has 15 distinct vertices, does not
use the deleted vertex, and uses graph edges including the closing edge.
No claim about exhaustiveness of the search is needed for this upper bound.

`Stable15.lean` checks edge count, simplicity (ordered endpoints, no repeats),
and the 15-cycle certificates in Lean 4.19.0 with Std only. Run:
`lean Stable15.lean`. `edgeCount` is axiom-free; `deletionCycle` uses only
`propext` and `Quot.sound`, not custom axioms or placeholders.
`python3 stable15_verify.py` independently finds and checks cycles by exact DFS.

## Lower bound
The paper by Cichacz, Görlich, Zwonek and Żak, *On (C_n;k) Stable Graphs*,
Electronic Journal of Combinatorics 18(1), #P205 (2011), gives
`stab(C_n;1) ≥ n + ceil(2 sqrt(n−1))`. At n=15 this is 23.
The authors explicitly leave this case between 23 and 24 in their concluding
remarks. Source: https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p205

Here is also a short mathematical lower-bound argument for n=15
(not part of the attached Lean proof). Suppose a stable graph has E≤22.
Keeping only edges on 15-cycles and discarding isolated vertices preserves
stability and leaves all degrees at least two. A component consisting entirely
of degree-two vertices would itself be a 15-cycle. A chain with interior
degree-two vertices and both ends at the same branch vertex likewise must
be a 15-cycle, since its edges are on 15-cycles. In either case deleting
a vertex of that cycle forces an edge-disjoint 15-cycle, contradicting E≤22.
So every degree-two vertex lies on a chain with distinct endpoints of
degree at least three. Write N for the vertex count and B for the number of
vertices of degree at least three. On deleting one such branch vertex, every
degree-two vertex on a chain incident with it is unavailable to a surviving
cycle. Hence each branch vertex is incident with at most N−16 such chain
vertices, and double counting gives 2(N−B)≤B(N−16). The handshake lemma
gives B≤2(E−N). Since N≥16, these imply N≤(22−N)(N−14), or
(N−17)(N−18)+2≤0, impossible for integral N.

## Novelty and sharing
Targeted searches did not surface a later determination of this exact
case; that is not a proof of priority. Before public posting, ask the
original authors or a graph theorist to check the construction and whether
they know earlier work. Keep the certificate and exact search code alongside
any public note, cite the 2011 lower bound, and disclose AI assistance.
