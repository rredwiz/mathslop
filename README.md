# mathslop

I wanted to see what would happen if I threw some compute at math problems and made the results easy to check. This branch is the finished stuff: every claim below has a matching Lean proof. If you just want to see something cool, start with the 15-dot loop.

## Lean-proven results

| What Lean proves | Why it’s cool |
| --- | --- |
| [23 links is the minimum for a 15-dot loop that survives any single deletion](stable-cycles/Exact15.lean) | Draw the network with 18 dots. Cross out whichever dot you want. A 15-dot loop survives. Lean also proves that 22 links or fewer can never do this. |
| [Exact minima for infinitely many loop sizes](stable-cycles/LadderExact.lean) | A ladder design makes the loop survive a missing dot. Lean proves that no smaller network works for this family. For example, a 19-dot loop needs 28 links. |
| [Squares of sizes 1–10 need exactly 3 extras](square-tilings/exact10/General10.lean) | Add squares of sizes 2, 5, and 6 to fill a 15 × 30 rectangle. Lean checks the layout and rules out every axis-parallel tiling with fewer extras. |
| [Squares of sizes 1–11 tile a 19 × 27 rectangle with 4 extras](square-tilings/Tiling11.lean) | One of each size from 1 to 11, plus three more 1s and a 2, fits exactly. |
| [Squares of sizes 1–12 tile a 21 × 36 rectangle with 3 extras](square-tilings/Tiling12.lean) | The bigger set still fits with just 15 squares total. |
| [Sizes 1–13 fit with 5 extras](square-tilings/Tiling13.lean) and [sizes 1–14 fit with 4](square-tilings/Tiling14.lean) | Both layouts use 18 squares. Lean checks every cell. |

The two loop results prove **exact minima**. The family covers loop lengths \(n=ab+3\), where \(a\ge3\), \(b\ge2\), and \(|a-b|\le2\); the minimum is \(n+a+b+1\) links. The size-10 tiling is also an exact minimum. The other tiling rows prove the layouts, not that their counts are minimal. A working layout does settle one narrower question: [five extras can’t be the minimum for sizes 1–10, because three already work](square-tilings/A365236.lean).

## Run it

Install [Lean through Elan](https://lean-lang.org/install/). The repo pins Lean 4.19.0. No mathlib needed.

```bash
lean stable-cycles/Stable15.lean  # check the example
# The full script also checks why fewer than 23 links are impossible.
bash scripts/check-lean.sh

# Full size-10 minimum proof (a separate, longer replay)
sh square-tilings/exact10/check.sh
```

For background: [the original stable-graphs paper](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p205) and [the square-tiling question on OEIS](https://oeis.org/A365236). This is AI-assisted work shared for verification. In-progress work lives on [`research-wip`](https://github.com/rredwiz/mathslop/tree/research-wip), not on `main`.
