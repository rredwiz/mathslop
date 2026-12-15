# A second proof for a(10) = a(12) = 3

The explicit constructions in more_upper.py use just three extra squares in each case. This independent lower-bound check avoids the graph method entirely.

**Why there is a finite cap in these two cases.** Write S = 1 + 2 + ... + n. Suppose there is a tiling with at most two extra squares, and choose one minimizing that number. If an extra square spans the entire width or height, remove it and slide the remaining portions together. This produces a smaller solution, a contradiction. Thus every extra square has at least one exposed side facing other tiles in each of the two perpendicular directions.

Take an extra square of side b. Along one exposed horizontal side, the neighboring squares with positive contact length have a total side length of at least b. The same holds along one exposed vertical side. The two sets are disjoint: a square touching the horizontal side over a positive length projects into the interior of the original square's horizontal span, while a neighbor touching a vertical side lies outside that span. At most one other extra square is available. One of the two sets therefore consists entirely of mandatory squares, so b ≤ S.

This bound does not follow simply from the largest mandatory side being n. It uses minimality and the restriction to at most two extras. It need not hold for arbitrary numbers of extras.

**Why the skyline traversal is complete.** Squares align with the outer rectangle because edge contacts propagate orientation through the tiling. The rectangle has integer side lengths, obtained by summing lengths along each boundary. Every tile has integer coordinates in a coordinate system based at a rectangle corner: intersect the tiling with generic horizontal and vertical lines through the tile. Starting from the rectangle boundary, one crosses whole integer lengths to reach each tile.

Enumerate 0 ≤ a ≤ b ≤ S, using zero for an absent tile. For each multiset, try every width dividing its area from the largest side through the square root of the area. Rotation covers all larger widths. This gives 353 rectangle cases for n = 10 and 1,175 for n = 12.

Maintain the filled height in each column. A local minimum plateau is a run of columns at the same height whose neighbors, when present, are higher. In a completion, the cell just above its left endpoint must belong to a square whose lower-left corner is there: a placement extending left or down would meet an already filled cell or pass outside the rectangle. The square cannot go past the right end of the plateau, either. Try each available side length that fits. Repeat until the tiling is complete or no option remains. Reject a partial state early only if no consecutive run of columns has enough room for the largest remaining square.

**Replay.** From the directory containing these files:

    python3 more_upper.py
    g++ -std=c++17 -O3 -Wall -Wextra strips.cpp -o strips
    ./strips

The expected output is in strips.txt. This is a computer-assisted proof, not a proof of optimality in Lean.

