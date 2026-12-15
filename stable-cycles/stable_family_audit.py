"""Independent finite audit for a C_(ab+3) vertex-stable family. Python 3.8+.

No third-party libraries; no imported certificate or precomputed core cycles.
Run 'python3 stable_family_audit.py' for a sweep, or give a b for one example.
A sweep checks instances, not an infinite proof or a priority claim.
"""
from itertools import chain
from math import isqrt
import sys

def undirected(x,y):
    return (x,y) if x<y else (y,x)

def edges(path):
    return [undirected(x,y) for x,y in zip(path,path[1:])]

CORE = {(0,1),(0,2),(0,3),(1,4),(1,5),(2,4),(2,6),(3,5),(3,7),
        (4,8),(5,9),(6,7),(6,9),(7,8),(8,9)}
MARK = {(0,3),(1,5),(6,9),(7,8)}
LINK = {(6,7),(8,9)}
LEFT, RIGHT = (6,9), (7,8)

def walks(path,remaining,available):
    if not remaining:
        yield path
    for y in sorted(remaining):
        if undirected(path[-1],y) in available:
            yield from walks(path+[y],remaining-{y},available)

def find_templates():
    vertices=set(range(10))
    templates=[]
    for v in range(10):
        start=min(vertices-{v})
        paths=[p+[start] for p in walks([start],vertices-{v,start},CORE)
               if p[1]<p[-1] and undirected(start,p[-1]) in CORE]
        assert len(paths)==1
        p=paths[0]
        assert len(set(edges(p))&MARK)==3 and len(set(edges(p))&LINK)==1
        if p[0] in LEFT and p[1] in RIGHT or p[0] in RIGHT and p[1] in LEFT:
            raise AssertionError('rotate necessary')
        start=next(i for i,(x,y) in enumerate(zip(p,p[1:])) if undirected(x,y) in LINK)
        p=p[start+1:]+p[1:start+1]
        if p[0] not in LEFT:
            p=p[::-1]
        assert p[-1]==RIGHT[LEFT.index(p[0])]
        assert len(set(p))==len(p)==9 and v not in p
        templates.append(p)
    for j,left in enumerate(LEFT):
        # Look for Hamilton paths connecting opposite terminal rails and using every mark.
        p=next(p for p in walks([left],vertices-{left},CORE-LINK)
               if p[-1]==RIGHT[1-j] and MARK.issubset(edges(p)))
        templates.append(p)
    return templates

TEMPLATES=find_templates()

def audit(a,b):
    assert a>=3 and b>=2
    m=a-3
    n=a*b+3
    columns=[(10+2*i,11+2*i) for i in range(m)]
    ends=[LEFT]+columns+[RIGHT[::(-1 if m%2 else 1)]]
    rails=[undirected(x,y) for u,v in zip(ends,ends[1:]) for x,y in zip(u,v)]
    marks=sorted(MARK)+columns
    graph=list(CORE-MARK-LINK)+rails
    expansion={}
    fresh=10+2*m
    for x,y in marks:
        block=list(range(fresh,fresh+b-2))
        fresh+=b-2
        expansion[x,y]=block
        expansion[y,x]=block[::-1]
        graph+=edges([x]+block+[y])
    G=set(graph)
    assert len(G)==len(graph)==n+a+b+1
    assert all(0<=x<y<fresh for x,y in G)
    assert set(chain.from_iterable(G))==set(range(fresh)) and fresh==n+b-1
    lower=n+isqrt(4*(n-1)-1)+1
    assert (lower==len(G))==(abs(a-b)<=2)
    covered=set()
    def check(path,skip,omitted):
        # Follow the ladder left to right, closing with the reversed core path.
        j=LEFT.index(path[0])
        w=[path[0]]
        for i,c in enumerate(columns):
            w.append(c[j])
            if i!=skip:
                j^=1
                w.append(c[j])
        w+=path[::-1]
        assert w[-1]==w[0]
        expanded=[w[0]]
        for x,y in zip(w,w[1:]):
            expanded.extend(expansion.get((x,y),[]))
            expanded.append(y)
        assert omitted not in expanded
        assert len(expanded)==n+1 and len(set(expanded))==n and expanded[0]==expanded[-1]
        assert set(edges(expanded))<=G
        # Register every vertex absent from this cycle, including all subdivisions.
        covered.update(set(range(fresh))-set(expanded))
    for v in range(10):
        check(TEMPLATES[v],-1,v)
    for i,c in enumerate(columns):
        for j,x in enumerate(c):
            check(TEMPLATES[10+((i%2)^(1-j))],i,x)
    assert covered==set(range(fresh))
    return len(covered)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O so assertions are enabled.')
    if len(sys.argv)==3:
        cases=[tuple(map(int,sys.argv[1:]))]
    else:
        cases=[(a,b) for a in range(3,51) for b in range(max(a-2,2),a+3)]
        cases += [(3,9),(8,2),(20,37)]
    total=sum(audit(*pair) for pair in cases)
    print(f'Passed {len(cases)} cases, {total} vertex deletions, including subdivisions.')
