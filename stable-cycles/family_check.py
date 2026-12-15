"""Check all finite certificates of the ab+3 family construction (Python >=3.10)."""
from itertools import pairwise
from math import isqrt
def edge(i,j):
    return tuple(sorted((i,j)))
def edges_of(walk):
    return {edge(x,y) for x,y in pairwise(walk)}
def parse(text):
    return [tuple(map(int,e)) for e in text.split()]
base = parse("03 15 69 78 01 02 14 24 26 35 37 48 59 67 89")
marked = set(base[:4])
links = set(base[-2:])
rows = [list(map(int,s)) for s in ("142698735","024876953","014876953","015967842","015378962","014269873","024159873","026984153","024159673","026784153")]
paths = [list(map(int,s)) for s in ("6951420378","9620351487")]
for i,row in enumerate(rows):
    edges = edges_of(row+[row[0]])
    assert len(row)==9 and set(row)==set(range(10))-{i}
    assert edges <= set(base) and len(edges & marked)==3 and len(edges & links)==1
for i,path in enumerate(paths):
    edges = edges_of(path)
    assert len(path)==10 and set(path)==set(range(10))
    assert marked <= edges <= set(base)-links
    assert (path[0],path[-1])==[(6,8),(9,7)][i]

def construct(a,b):
    m = a-3
    columns=[(6,9)]+[(10+2*i,11+2*i) for i in range(m)]+[(7,8) if m%2==0 else (8,7)]
    long=sorted(marked)+columns[1:-1]
    edges=set(base)-links-marked
    for c,d in pairwise(columns):
        edges.update(edge(i,j) for i,j in zip(c,d))
    interiors={e:list(range(10+2*m+k*(b-2),10+2*m+(k+1)*(b-2))) for k,e in enumerate(long)}
    for e in long: edges |= edges_of([e[0]]+interiors[e]+[e[1]])
    def zig(rail,skip=None):
        p=[columns[0][rail]]
        for j in range(1,m+1):
            p.append(columns[j][rail])
            if j!=skip:
                rail=1-rail
                p.append(columns[j][rail])
        return p+[columns[-1][rail]]
    def expand(cycle):
        p=[]
        for x,y in pairwise(cycle+[cycle[0]]):
            p.append(x)
            mids=interiors.get(edge(x,y),[])
            p+=mids if x<y else mids[::-1]
        return p
    cycles=[]
    for row in rows:
        p=[]
        for x,y in pairwise(row+[row[0]]):
            p.append(x)
            if edge(x,y) in links:
                z=zig(0 if edge(x,y)==(6,7) else 1)
                if x!=z[0]:z=z[::-1]
                assert (x,y)==(z[0],z[-1])
                p+=z[1:-1]
        cycles.append(expand(p))
    for j in range(1,m+1):
        for r in range(2):
            z=zig(r,j)
            assert (z[0],z[-1])==(paths[r][0],paths[r][-1])
            cycles.append(expand(paths[r]+z[-2:0:-1]))
    return edges,cycles

if __name__=='__main__':
    count=0
    for a in range(3,21):
        for b in range(max(3,a-2),a+3):
            n=a*b+3
            edges,cycles=construct(a,b)
            vertices={x for e in edges for x in e}
            assert len(edges)==n+a+b+1==n+isqrt(4*(n-1)-1)+1
            assert all(i<j for i,j in edges)
            common=vertices.copy()
            for c in cycles:
                assert len(c)==len(set(c))==n
                assert edges_of(c+[c[0]]) <= edges
                common.intersection_update(c)
            assert not common
            count+=1
    print(f'PASS: full base table, both paths, and {count} finite parameter pairs.')
