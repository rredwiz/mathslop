"""Generate the possible marginals of c652-r12-c13-a0, no symmetry assumption.
Profiles fit a superset of the subcase; A=0 is imposed by the subsequent search.
"""
from itertools import combinations
from collections import defaultdict
from sys import stderr
R = tuple(range(22))
S = tuple(range(-10,11))
def axes():
    for k in (12,13):
        out=defaultdict(list)
        costs = tuple((i-11)**2 for i in R)
        threshold = 1610 if k==12 else 1635
        for t in combinations(R,k):
            z = 891+sum(costs[i] for i in t)
            if z<threshold:continue
            s = 231+sum(t)
            for j in ((i for i in R if i not in t and i!=2 and i!=3) if k==13 else [None]):
                Z = z-(0 if j is None else costs[j])
                if Z<threshold:continue
                T = tuple(1+(i in t)-(i==j) for i in R)
                out[s-(j or 0),Z,sum(T[1::2])].append(T)
        print(k, sum(map(len,out.values())),file=stderr)
        yield out
def diags(D,h):
    for t in combinations(D,16):
        if h==0 and 0 not in t:continue
        z=2*sum((i-h)**2 for i in t)
        if z>876:continue
        for p,q in combinations(set(D)-set(t),2):
            Z=z+(p-h)**2+(q-h)**2
            if Z>876:continue
            T=tuple(2*(i in t)+(i in (p,q)) for i in D)
            if h==11 and (T[2]==0 or T[3]==0):continue
            yield Z,2*sum(t)+p+q,T
def generate():
    rows,cols=axes()
    U = list(diags(R,11))
    V = list(diags(S,0))
    print(len(U),len(V),file=stderr)
    bys=defaultdict(list)
    for s,z,o in rows:bys[s].append((z,o))
    for u,us,ut in U:
        for v,vs,vt in V:
            if u+v>1709:continue
            for y,o in bys[us-vs]:
                x=2*(u+v)-y
                for xt in cols.get((us+vs,x,o),[]):
                    for yt in rows[us-vs,y,o]:
                        yield xt+yt+ut+vt
if __name__=='__main__':
    a=sorted(generate())
    assert len(a)==len(set(a))
    print(len(a))
    print(len(a),file=stderr)
    for t in a:print(*t)
