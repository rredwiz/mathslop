"""Independent verifier. Python 3.10+, no packages."""
from itertools import combinations
from collections import defaultdict
from math import gcd
def diagonal(D,h):
  for d in combinations(D,16):
    for e in combinations([x for x in D if x not in d],2):
      t=d+d+e
      v=sum((x-h)**2 for x in t)
      if v<=864:
        yield (v,sum(t),tuple(t.count(i) for i in D))
def profiles():
  rows=defaultdict(list)
  for b in combinations(range(22),12):
    r=tuple(1+(i in b) for i in range(22))
    q=sum((i-11)**2*r[i] for i in range(22))
    if q>=1635:rows[sum(b)+231,q].append(r)
  U=list(diagonal(range(22),11));V=list(diagonal(range(-10,11),0))
  for u,s,a in U:
    if not a[2] or not a[3]: continue
    for v,t,b in V:
      if b[10]!=2:continue
      for q in range(1635,1698):
        for x in rows[s+t,q]:
          for y in rows[s-t,2*(u+v)-q]:
            if sum(x[::2])==sum(y[::2]):yield x+y+a+b
if __name__=='__main__':
  data=open("cases").read().split()
  n=int(data[0]); data=list(map(int,data[1:]));assert len(data)==n*87
  P=list(profiles())
  print(len(P),n)
  assert sorted(P)==sorted(tuple(data[i:i+87]) for i in range(0,len(data),87))
  print("independent profile generation agrees")
