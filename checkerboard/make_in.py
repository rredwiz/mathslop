from moments import *
M=list(admissible(*gen()))
print(len(M))
for ut,ui,vt,vi,xt,yt in M:
 for l,keys in zip((tuple(range(22))+xt,tuple(range(22))+yt,ut+ut+ui,vt+vt+vi),(range(22),range(22),range(22),range(-10,11))):
  print(*(l.count(i) for i in keys))
