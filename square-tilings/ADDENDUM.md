# Addendum: exact value for 12
The verified 21×36 witness in Tiling12.lean contains one square of each size
1–12, and one additional square each of sizes 3, 4 and 9. All 756 unit cells
are covered exactly once, with no outside tile. Thus at most three extras
are needed. If two extras sufficed there would be at most 14 tiles containing
all sizes 1–12 and in particular sizes 1–11. The exact graph lower-bound
checks rule out any such tiling with 13 or 14 tiles, and the 12-tile case
is already excluded by the 1–10 lower bound. Hence a(12)=3.

Tiling10.lean and Tiling12.lean check constructions in Lean 4.19.0 without
axioms. The lower bounds use the exhaustive program and its independent
modular replay, not Lean. The extension file's constructions for 13 and 14
are upper bounds only in this package. OEIS prior art: https://oeis.org/A365236 .
Nothing is a claim of priority until further literature review.
