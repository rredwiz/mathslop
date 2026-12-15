# A 3-second check for a(10) = a(12) = 3

In [OEIS A365236](https://oeis.org/A365236), one square of each side 1 through n must be used. Other squares may have any positive integer side, including a side greater than n. The objective is to minimize the number of extra squares in a rectangular tiling.

**Upper bounds.** For n = 10 use extra sides 2, 5, 6 in a 15 by 30 rectangle. For n = 12 use 3, 4, 9 in a 21 by 36 rectangle. The coordinates and exact coverage tests are in A365236.lean and more_upper.py.

**Lower bounds.** Suppose there is a solution with at most two extra squares, and choose one with as few extras as possible. Let S = 1 + ... + n. The sides of all tiles are parallel to the rectangle sides: a shared edge of positive length forces matching orientation, and a path between tile interiors can avoid all vertices. A generic horizontal or vertical line through a tile crosses whole integer tile widths before entering it. This proves that all coordinates and rectangle dimensions are integers when measured from a corner.

Every extra has side at most S. Indeed, an extra spanning the entire width or height could be removed by joining the remaining slabs, contradicting minimality. So for any extra of side b there is a horizontal side and a vertical side facing other tiles. The neighbors with positive contact along the horizontal side have total side length at least b. The same holds along the vertical side. These two sets are disjoint: a tile with positive contact along the horizontal side projects into the interior of the first square's horizontal span, while a neighbor along the vertical side lies outside that span. At most one other extra exists. One neighbor set therefore contains only mandatory tiles, proving b ≤ S.

Enumerate the zero-, one- and two-extra multisets up to S. For each, the area is fixed. Rotate the rectangle so its width is the shorter dimension. Test every area divisor from the largest tile side through the integer square root of the area. There are 353 cases for n = 10 and 1,175 for n = 12.

For each candidate, ignore horizontal positions. Sweep upward, keeping only the active squares' side lengths and the heights at which they end. At the bottom choose any subset of tiles whose sides sum to the width. At the first height where one or more tiles end, remove them. The unused squares starting there must have side lengths summing to exactly the lost width: starting earlier would exceed the available width; starting later would leave a gap. Try every such subset, repeating until all tiles end at the top. The search is a relaxation: it may accept impossible arrangements, but every actual tiling has such a schedule.

No candidate survives, so neither n admits a tiling with fewer than three extras. Both positive controls pass. The proof of exclusion uses standard Python, not Lean.

## Reproduce

    python3 sweep.py
    python3 more_upper.py
    lean A365236.lean

The first two commands use no packages. The expected logs are sweep.txt and more_upper.txt. The last command uses Lean 4.19.0 with Std, no mathlib; A365236.log lists the axiom checks. The Lean statements certify the examples and the direct disproof of the proposed value 5 for n = 10. They do not certify the Python exclusion.

