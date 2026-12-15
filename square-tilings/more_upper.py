"""Explicit rectangle tilings for OEIS A365236, n=1..14. Python 3, no packages.

Each (x,y,s) denotes [x,x+s) × [y,y+s).  The half-open convention assigns
boundary points consistently. Taking closures gives the conventional tiling.
n=1..9 reproduce the example side multisets in OEIS.
n=10 is the candidate improvement; n=11 uses Scheuerle's tiling, transposed.
"""
from collections import Counter

WITNESSES = {
    1: (1,1, [(0,0,1)]),
    2: (2,3, [(0,0,2),(0,2,1),(1,2,1)]),
    3: (3,5, [(0,0,3),(0,3,2),(2,3,1),(2,4,1)]),
    4: (7,8, [(0,0,4),(4,0,3),(4,3,3),(0,4,4),(4,6,2),(6,6,1),(6,7,1)]),
    5: (8,9, [(0,0,5),(5,0,3),(5,3,2),(7,3,1),(7,4,1),(0,5,4),(4,5,4)]),
    6: (9,14, [(0,0,6),(6,0,3),(6,3,3),(0,6,5),(5,6,4),(5,10,4),
              (0,11,3),(3,11,2),(3,13,1),(4,13,1)]),
    7: (13,16, [(0,0,7),(7,0,6),(7,6,6),(0,7,4),(4,7,3),(4,10,1),
               (5,10,2),(0,11,5),(5,12,4),(9,12,4)]),
    8: (14,15, [(0,0,8),(8,0,6),(8,6,1),(9,6,5),(8,7,1),(0,8,7),
               (7,8,2),(7,10,2),(9,11,1),(10,11,4),(7,12,3)]),
    9: (15,21, [(0,0,9),(9,0,6),(9,6,4),(13,6,2),(13,8,2),(0,9,5),
               (5,9,4),(9,10,3),(12,10,3),(5,13,1),(6,13,1),(7,13,8),(0,14,7)]),
    10: (15,30, [(0,0,10),(10,0,5),(10,5,5),(0,10,9),(9,10,6),(9,16,6),
                (0,19,4),(4,19,2),(6,19,3),(4,21,2),(6,22,1),(7,22,8),(0,23,7)]),
    11: (19,27, [(0,0,11),(11,0,8),(11,8,3),(14,8,5),(0,11,7),(7,11,6),
                (13,11,1),(13,12,1),(13,13,4),(17,13,2),(17,15,2),
                (7,17,1),(8,17,1),(9,17,10),(0,18,9)]),
    12: (21,36, [(0,0,12),(12,0,9),(12,9,9),(0,12,8),(8,12,4),(8,16,4),(12,18,2),
                (14,18,7),(0,20,6),(6,20,3),(9,20,5),(6,23,3),(9,25,1),
                (10,25,11),(0,26,10)]),
    13: (28,34, [(0,0,13),(13,0,8),(21,0,7),(21,7,1),(22,7,6),(13,8,4),
                (17,8,5),(13,12,3),(16,12,1),(16,13,12),(0,13,11),(11,13,2),
                (11,15,5),(11,20,5),(0,24,10),(10,24,1),(10,25,9),(19,25,9)]),
    14: (25,48, [(0,0,14),(14,0,11),(14,11,3),(17,11,8),(0,14,12),(12,14,5),
                (12,19,13),(0,26,12),(12,32,7),(19,32,6),(19,38,6),(0,38,10),
                (10,38,1),(11,38,1),(10,39,9),(19,44,4),(23,44,2),(23,46,2)]),
}
BOUND = [0,0,1,1,3,2,4,3,3,4,3,4,3,5,4]

def check(n, width, height, squares):
    if not all(s > 0 for x,y,s in squares):
        raise ValueError("Nonpositive side")
    sizes = Counter(s for x,y,s in squares)
    mandatory = Counter(range(1,n+1))
    if mandatory-sizes or len(squares)!=n+BOUND[n]:
        raise ValueError("Wrong sizes or count")
    covered = Counter((i,j) for x,y,s in squares
                      for i in range(x,x+s) for j in range(y,y+s))
    rectangle = Counter((i,j) for i in range(width) for j in range(height))
    if covered != rectangle:
        raise ValueError("Overlap, gap, or out of bounds")
    print(f"n={n:2d} {width:2d} x {height:2d}  cells={len(covered):3d}  "
          f"tiles={len(squares):2d}  extras={sorted((sizes-mandatory).elements())}")

if __name__=="__main__":
    for n in range(1,15):
        check(n,*WITNESSES[n])

