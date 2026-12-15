# Math Slop

This is an AI-assisted math notebook. Each entry says what we found and why it matters. **Lean** is a proof checker. It verifies the exact statements in the proof files, not every claim on this page.

## Running tally

1. **23 links are enough to keep a 15-dot loop after any one dot disappears.** [Our 18-dot network always has a surviving loop. A published bound says no network can do it with fewer links.]
2. **The same trick gives the minimum for infinitely many loop lengths.** [Add rungs to a ladder. If a dot goes missing, the loop can take a detour.]
3. **Squares of sizes 1–10 need exactly 3 extra squares.** [Add squares of sides 2, 5 and 6 to fill a 15 × 30 rectangle. Two extras or fewer never work.]
4. **Squares of sizes 1–11 need exactly 4 extras.** [A known layout uses 15 tiles. The search rules out every layout with 14 or fewer.]
5. **Squares of sizes 1–12 need exactly 3 extras.** [The 21 × 36 layout still uses just 15 tiles. The size-12 square that would count as an extra under the 1–11 rules is now required.]
6. **One 22 × 22 checkerboard case is ruled out.** [Squared-distance sums shrink this case to eight patterns, and exact searches reject them all. Many other cases remain.]
7. **A second 22 × 22 checkerboard case is ruled out.** [Two searches tried all 255 allowed line-count patterns. In every one, some rule would break before placing 34 points.]
8. **Erdős–Straus is still open.** [Lean verified that we only need to check primes in 34 groups. That’s still infinitely many numbers.]

## What is proved, and where?

### Loops that survive a missing dot
A *cycle* is a loop that comes back to its starting dot without visiting any other dot twice. Different deletions can leave different loops. To prove the 15-cycle answer, we needed both halves: a graph that works with 23 lines and a reason no graph with fewer lines works.

- [Proof note and lower bound](stable-cycles/Stable15-note.md)
- [Lean certificate for the 23-edge graph](stable-cycles/Stable15.lean)
- [Explicit surviving loops](stable-cycles/stable15_witness.json) and [independent Python checker](stable-cycles/stable15_verify.py)
- [Written proof for the ladder family](stable-cycles/family.md) and [independent finite spot checks](stable-cycles/stable_family_audit.py). The infinite-family proof is not yet formalized in Lean.

Lean checks the construction, not the lower bound. The [2011 paper by Cichacz, Görlich, Zwonek and Żak](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p205) supplies the lower bound and explicitly left the 15-cycle case at 23 or 24. We did not find an earlier exact answer in the sources checked; that is not a claim of guaranteed priority.

### Squares that fill a rectangle
[OEIS A365236](https://oeis.org/A365236) asks how many extra integer-sided squares you need to pack one square of each side length 1 through n into a rectangle with no gaps or overlaps. Extras can repeat a size or be larger than n.

- [Lean construction file](square-tilings/A365236.lean) and standalone certificates for [10](square-tilings/Tiling10.lean), [11](square-tilings/Tiling11.lean), and [12](square-tilings/Tiling12.lean).
- [Why fewer are impossible](square-tilings/PROOF.md), with the [size-12 addendum](square-tilings/ADDENDUM.md).
- [Exact search](square-tilings/lower.cpp), [independent replay](square-tilings/modular_replay.cpp), and a [separate small Python exclusion](square-tilings/SWEEP.md).

Lean checks the layouts. For n = 10, a working layout with three extras already disproves the proposed minimum of five. Ruling out smaller counts for n = 10, 11 and 12 takes a separate exhaustive search outside Lean. For [n = 13](square-tilings/Tiling13.lean) and [n = 14](square-tilings/Tiling14.lean) we only have **upper bounds** here: five and four extras work, respectively, and the optimality checks are not included in this snapshot.

### Two pieces of the 22 × 22 checkerboard
Pick points of one checkerboard color with no three points on one straight line. The [upstream project](https://github.com/Grisha-Pochuev/monochromatic-no-three-in-line-solver/blob/main/START_HERE.md) knows 33 points are possible and asks whether 34 are possible.

[Case c652-r12-c12-a1 and replay instructions](checkerboard/README.md). The first case is ruled out by exact search. In [case c652-r12-c13-a0](checkerboard/c652-r12-c13-a0/README.md), Lean checks the reasoning that narrows the search, and two independent programs reject all 255 remaining patterns. Neither result settles the whole board.

### Requiem: what is missing?
Erdős–Straus asks whether, for every integer n ≥ 2, we can write 4/n as the sum of three fractions whose numerators are 1 and whose denominators are positive integers. For example, 4/5 = 1/2 + 1/4 + 1/20.

- [Exact remaining goal](requiem/Channels9240.lean): find a divisor passing one of two tests for every prime whose remainder after division by 9,240 is on [this list of 34 remainders](requiem/Goal9240.lean).
- [Proof ladder and scope](requiem/README.md), [previous clean build log](requiem/LEAN-CHECK.txt), and [the exact 28th-try example](requiem/ExactBridge.lean).

The reductions and the example are checked. **No file proves the full conjecture.**

## Run the Lean proofs

Install [Lean through Elan](https://lean-lang.org/install/). This repository pins Lean 4.19.0 and uses its standard library.

```bash
bash scripts/check-lean.sh
```

The script compiles the proof modules from source and prints their axiom dependencies. The first Requiem build can take a minute or two. The other replay scripts are documented in their own folders; they use Python 3 or a C++17 compiler.

## Before sharing any result

Keep the exact claim, checkable artifacts, earlier sources, and disclosure of AI assistance together. A timeout is not a proof. A verification of one case is not a verification of every case. These notes are for verification and discussion; they are not a claim of priority or peer review.
