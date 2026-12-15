# mathslop

I wanted to see if I could throw some compute at small open math problems and actually get something worth checking. This is the notebook. I’m coming at it from software, so the goal is to make it easy to understand what happened and rerun the checks yourself.

If you only read one result, start with **the 15-dot loop**. Draw a network with 18 dots and 23 links. Cross out any one dot. There’s still a loop that visits exactly 15 dots. Lean checks every deletion. A published lower bound says 22 links can’t do it, so 23 is the minimum.

## What’s actually proved?

**Everything below is WIP in Lean unless the full claim is marked Lean-proven.** A written proof, a published bound, and an independent search are useful evidence, but they don’t count as a finished Lean proof here.

**Lean-proven** means the proof checker verifies the exact statement in the file. Think of it as a build that checks the mathematical claim, not just a test that samples a few inputs. **Search-checked** means an exhaustive program checked the cases outside Lean. **WIP** means the bigger question is still open here.

| Result | Status | Why it matters, in plain English |
| --- | --- | --- |
| [15-dot loop: 23 links is optimal](stable-cycles/Stable15-note.md) | **Construction: Lean-proven. Minimum: WIP in Lean** | You can lose any dot and keep a 15-dot loop. Nobody can build a network that does this with fewer than 23 links. |
| [Same trick for infinitely many loop sizes](stable-cycles/family.md) | **WIP in Lean (written proof)** | The ladder design scales. You don’t have to invent a new graph every time. |
| [Square sizes 1–10: 3 extras](square-tilings/PROOF.md) | **Layout: Lean-proven. Minimum: WIP in Lean** | Three extra squares fill the gaps in a rectangle. The search rules out using fewer. |
| [Square sizes 1–11: 4 extras](square-tilings/Tiling11.lean) | **Layout: Lean-proven. Minimum: WIP in Lean** | The known layout takes four extras. Three or fewer don’t fit. |
| [Square sizes 1–12: 3 extras](square-tilings/ADDENDUM.md) | **Layout: Lean-proven. Minimum: WIP in Lean** | A size-12 square that counted as an extra before is required now. The rectangle still uses only 15 tiles. |
| [Square sizes 1–13 and 1–14](square-tilings/A365236.lean) | **Lean-proven layouts; optimality WIP here** | Five extras work for 13 sizes, and four work for 14. This repo doesn’t certify that those are the fewest. |
| [First 22 × 22 checkerboard case](checkerboard/README.md) | **WIP in Lean (search-checked case)** | One way of trying to place 34 dots without lining up three can’t work. |
| [Second 22 × 22 checkerboard case](checkerboard/c652-r12-c13-a0/README.md) | **Bounds: Lean-proven. Full case: WIP in Lean** | Lean checks the bounds used to narrow the options. Independent searches then rule out all 255 remaining patterns in this case. |
| [Erdős–Straus](requiem/README.md) | **WIP; intermediate results proven in Lean** | Can you always split 4/n into three fractions with 1 on top? Lean helps narrow the search to primes in 34 groups. That still leaves infinitely many primes. |

## Try it yourself

Install [Lean through Elan](https://lean-lang.org/install/). The repo pins Lean 4.19.0. You don’t need mathlib.

```bash
# Start here: check the 15-dot construction
lean stable-cycles/Stable15.lean

# Check every Lean file in the notebook
bash scripts/check-lean.sh
```

The search code runs separately. Start with the [tiling replay notes](square-tilings/SWEEP.md) or the two checkerboard case links above. Those replays use Python or C++, not Lean.

## Sources and scope

- The [2011 stable-graphs paper](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p205) gives the lower bound and leaves 23 vs. 24 open in its concluding remarks. The [15-cycle proof note](stable-cycles/Stable15-note.md) links the source and explains how to check the construction.
- The square puzzle is [OEIS A365236](https://oeis.org/A365236). The checkerboard cases come from the [upstream solver’s open-case list](https://github.com/Grisha-Pochuev/monochromatic-no-three-in-line-solver/blob/main/START_HERE.md).
- This is AI-assisted work, shared so it can be checked. I’m not claiming priority or peer review. If you spot a wrong assumption, a missing case, or an earlier result, that’s useful feedback.
