"""A365236(10) and A365236(12) lower bounds. Standard-library Python 3.
This verifier only checks a necessary one-dimensional projection condition.
It does not test how squares fit horizontally within a row.
"""
from functools import lru_cache
from itertools import combinations_with_replacement
from math import isqrt

def can_sweep(width, height, sizes):
    @lru_cache(None)
    def split(rest, target):
        """All pairs (chosen, unused) for which sum(chosen)=target."""
        if target == 0:
            return [((), rest)]
        if not rest or target < 0 or target > sum(rest):
            return []
        a, tail = rest[0], rest[1:]
        return ([((a,)+chosen, unused)
                 for chosen,unused in split(tail, target-a)] +
                [(chosen, (a,)+unused)
                 for chosen,unused in split(tail, target)])

    @lru_cache(None)
    def visit(row, active, rest, need):
        # active: tuples of (top, side) surviving the last event
        if row == height:
            return not rest and not active
        # rest is nonincreasing. No unplaced tile can extend past the top.
        if rest and row + rest[0] > height:
            return False
        for new,unused in split(rest, need):
            placed = sorted(active + tuple((row+s,s) for s in new))
            t = placed[0][0]
            gap = sum(s for top,s in placed if top == t)
            keep = tuple((top,s) for top,s in placed if top > t)
            if visit(t, keep, unused, gap):
                return True
        return False

    result = visit(0, (), tuple(sorted(sizes,reverse=True)), width)
    nodes = visit.cache_info().misses
    visit.cache_clear()
    split.cache_clear()
    return result, nodes

def exclude(n):
    base = tuple(range(1,n+1))
    S = sum(base)
    for k in range(3):
        cases = nodes = 0
        for extra in combinations_with_replacement(range(1,S+1), k):
            sizes = base + extra
            area = sum(s*s for s in sizes)
            for width in range(max(sizes),isqrt(area)+1):
                if area % width:
                    continue
                height = area // width
                valid, count = can_sweep(width,height,sizes)
                cases += 1
                nodes += count
                if valid:
                    raise RuntimeError(("projection survives",n,extra,width,height))
        print(f"n={n}  extras={k}  rectangles={cases}  states={nodes}  survivors=0")

if __name__ == "__main__":
    for n,extra,w,h in [(10,(2,5,6),15,30), (12,(3,4,9),21,36)]:
        if not can_sweep(w,h,tuple(range(1,n+1))+extra)[0]:
            raise RuntimeError("positive control failed")
        print(f"Positive control passed: n={n}, {w} by {h}, extra sizes {extra}.")
        exclude(n)

